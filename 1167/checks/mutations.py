"""Falsification plan. Compare each disposable copy at an explicit typed consumer.
Controls of conversion in the underlying drivers are recorded separately."""
from pathlib import Path
import csv, io, json, os, re, secrets, subprocess, sys
from typing import NamedTuple
from protocol import BASE,PRINCIPAL,CLOSED,CERT,ALLOWED,roots,exact_names,require,Rejected,sha,output,run
import variants,lock,judge,axiom_lists,checked_names

class Spec(NamedTuple):
    key: str
    group: str
    original: str
    change: str
    expected: str
    detector: str

# Derived from the actual control theorems. No assertion here is used in their proofs.
SEMANTIC=[
  ('SingleColour','statement','S','allow one colour','sharp','Control1167.Boundary.one_colour'),
  ('SmallTargets','statement','S','allow targets equal to r','sharp','Control1167.Boundary.weak_targets'),
  ('DifferentIndex','colour','same index','separate indices or omit homogeneity','attacks','Control1167.Attacks.colour_index'),
  ('ForgetOrder','statement','cardinal addition','size of ordinal successor','attacks','Control1167.Attacks.forgotten_order'),
  ('StrictOrdinal','Jensen','strict order bound','strict cardinal bound','attacks','Control1167.Attacks.strict_cutoff'),
  ('WeakOrdinal','Jensen','non-strict order bound','non-strict cardinal bound','attacks','Control1167.Attacks.wrong_cutoff'),
  ('NoDefault','Cohen','total name','omit default at incompatible conditions','attacks','Erdos1167.default_needed'),
  ('DenseNow','Cohen','dense refinements','demand the witness immediately','attacks','Control1167.Attacks.dense_not_immediate'),
  ('NewBit','Cohen','new predicate','require old definability','attacks','Puente.Cohen.genuinely_new'),
  ('NewFunction','Cohen','forced truth of newF','test only old functions','attacks','Erdos1167.newF_forced'),
  ('OldFunction','Cohen','ground truth of newF','test only old functions','attacks','Erdos1167.newF_not_holds'),
  ('ZeroContext','theory','all finite contexts','empty context alone for unrestricted theories','signatures',CERT+'zero_variables_insufficient')]
DRIVERS=['fresh','lean4lean-original','lean4lean-strict','nanoda']
TERM_TARGETS=[('Type',PRINCIPAL[0],'type changed to False','declTypeMismatch'),
              ('Argument',CERT+'weaken_consistency','replace hypothesis with inclusion in application','appTypeMismatch')]
AXIOMS=[('Postulate','insert a new postulate','Control3 is an axiom'),
        ('UsePostulate','reference that postulate in a proof','Control4 depends on the axiom Control3'),
        ('Hole','depend on a proof using sorryAx','Control2 depends on the axiom sorryAx'),
        ('NativeBool','typed alias of Boolean evaluation axiom','ControlBool depends on the axiom Lean.ofReduceBool'),
        ('NativeNat','typed alias of natural evaluation axiom','ControlNat depends on the axiom Lean.ofReduceNat'),
        ('Unsafe','insert an unsafe definition','Control5 is unsafe')]
FILES=[('NewLog','unaltered log','pass'),('Stale','reuse previous session','stale report'),
       ('Empty','checker exits 0 with no output','empty verifier output'),
       ('Failure','checker prints success but exits 7','failed stage diagnostic'),
       ('Missing','drop report for required stage','missing stage diagnostic'),
       ('Edit','append a byte to checker log','altered log diagnostic'),
       ('Hash','alter input digest','hash mismatch source.txt'),
       ('Extra','add unlisted file to complete release','SHA256SUMS: missing'),
       ('NoList','delete release inventory','missing SHA256SUMS'),
       ('Double','two worker diagnostics for one bad type, one for bad argument','pass'),
       ('Swap','reverse negative nanoda runs','missing or repeated nanoda control runs'),
       ('Accident','replace argument diagnostic with unrelated panic','unexpected nanoda diagnostic wrongarg'),
       ('Exit','remove argument exit code','abnormal exit for wrongarg'),
       ('Inconsistent','remove one thread diagnostic but keep its header','incomplete nanoda diagnostic wrongtype'),
       ('Membership','omit final theorem from checker inventory','incomplete inventory'),
       ('Skipped','skip nanoda stage','performed stages: missing'),
       ('Incomplete','omit a printed signature','signatures: missing')]

# The output index has independent formula rows as well as locked theorems.
# Keep these expectations separate from the graph writer and the judge.
GRAPH_ROWS=[
    ('GraphValid','unchanged',None,'pass'),
    ('GraphD','omit',CERT+'Finite.Degree','graph roots: missing'),
    ('GraphB','omit',CERT+'Local.Hyp','graph roots: missing'),
    ('GraphSC','omit',CERT+'SC','graph roots: missing'),
    ('GraphQ','omit','Erdos1167.FO.Q','graph roots: missing'),
    ('GraphFinal','omit',PRINCIPAL[0],'graph roots: missing'),
    ('GraphRepeat','repeat',CERT+'Local.Hyp','graph roots: duplicate entry'),
    ('GraphSubstitute','replace with an unlisted row',CERT+'Finite.Degree','graph roots: missing')]

def plan():
    rows=[]
    for c in variants.fixtures():
        if c.key.endswith('Base'): base=c.key
        rows.append(Spec(c.key,c.group,base,c.what,c.expected,'Lean explicit comparison'))
    for key,group,original,edit,stage,proof in SEMANTIC:
        effect='equivalence' if key in ['ForgetOrder','StrictOrdinal'] else 'counterexample'
        if key in ['NewFunction','OldFunction']: effect='separation pair'
        rows.append(Spec(key,group,original,edit,effect,proof))
    for j,d in enumerate(DRIVERS):
        rows.append(Spec('K'+str(j)+'Valid','kernel','locked roots','unchanged closure','pass',d))
        for key,original,edit,expected in TERM_TARGETS:
            rows.append(Spec('K'+str(j)+key,'kernel',original,edit,
                  'assertion failed: self.def_eq(u, v)' if d=='nanoda' else expected,d))
    for key,edit,expected in AXIOMS:
        rows.append(Spec('Axiom'+key,'kernel','allowed axiom environment',edit,expected,'Lean axiom audit'))
    for i,n in enumerate(CLOSED):
        rows.append(Spec('Root'+str(i),'reproduction','all locked names','omit '+n,
                         'missing or duplicate required root '+n,'root lock'))
    for key,edit,target,expected in GRAPH_ROWS:
        if edit=='omit':
            expected=f"graph roots: missing ['{target}'], unexpected []"
        if key=='GraphSubstitute':
            expected=f"graph roots: missing ['{target}'], unexpected ['ExtraFormula']"
        rows.append(Spec(key,'reproduction','graph/roots.tsv',edit+(' '+target if target else ''),
                         expected,'graph root comparison'))
    for key,edit,expected in FILES:
        rows.append(Spec('Report'+key,'reproduction','fresh and complete',edit,expected,
                         'report, signature or inventory validator'))
    exact_names([r.key for r in rows],[r.key for r in rows],'plan')
    return rows

def tab(header,rows):
    stream=io.StringIO()
    w=csv.writer(stream,delimiter='\t',lineterminator='\n')
    w.writerow(header)
    w.writerows(rows)
    return stream.getvalue()

def prepared():
    return tab(Spec._fields,plan())

def controls(folder,plans,record):
    for key,_,_,_,stage,n in SEMANTIC:
        f=folder/(stage+'.log')
        actual=[a for name,a in axiom_lists.lists(f.read_text()) if name==n]
        require(len(actual)==1 and actual[0]<=ALLOWED,'unchecked semantic control '+n)
        record(key,plans[key].expected,n,'logs/'+f.name)
    for j,d in enumerate(DRIVERS):
        start='K'+str(j)
        f=folder/(d+'.log')
        log=f.read_text()
        if d=='nanoda':
            meta=json.loads((folder/'nanoda-export.json').read_text())
            require(meta['type_control']['target']==PRINCIPAL[0] and
                    meta['argument_control']['affected']==[TERM_TARGETS[1][1]],'wrong exported copies')
            require('Checked '+str(meta['count'])+' declarations with no errors' in log,'missing good nanoda run')
            require('== result: passed' in log,'nanoda missing result')
        else:
            exact_names(re.findall(r'^REPLAYED (\S+)$',log,re.M),roots(),d)
            for _,n,_,_ in TERM_TARGETS: require('VALID '+n+'\n' in log,'missing valid copy '+n)
        record(start+'Valid','pass','all required names','logs/'+f.name)
        for key,n,_,tag in TERM_TARGETS:
            test=start+key
            if d=='nanoda':
                block='wrongtype' if key=='Type' else 'wrongarg'
                require(judge.export_controls(log)[block]>0,'ambiguous negative export '+block)
            else:
                require(log.count('REJECTED '+n+' '+tag+'\n')==1,'wrong first rejection '+test)
            record(test,plans[test].expected,n,'logs/'+f.name)
    audit=(folder/'audit.log').read_text()
    for key,_,msg in AXIOMS:
        require(msg in audit,'missing rejection '+key)
        record('Axiom'+key,msg,'separate temporary environment','logs/audit.log')

def evidence_tests(folder,out,work,plans,record):
    log=out/'evidence.jsonl'
    def run_one(key,fn):
        expected=plans[key].expected
        try: fn()
        except Rejected as e: result=str(e)
        else: result='pass'
        with log.open('a') as f: f.write(json.dumps({'case':key,'expected':expected,'actual':result},ensure_ascii=False)+'\n')
        require(result.startswith(expected),'wrong refusal for '+key+' '+result)
        record(key,expected,result,'logs/mutations/evidence.jsonl')
    names=roots()
    for i,n in enumerate(CLOSED):
        short=work/('roots'+str(i)+'.txt')
        short.write_text(''.join(x+'\n' for x in names if x!=n))
        run_one('Root'+str(i),lambda:roots(short))
    header,*source=(folder/'graph/roots.tsv').read_text().splitlines()
    for key,edit,target,_ in GRAPH_ROWS:
        data=source.copy()
        if target:
            selected=[i for i,line in enumerate(data) if line.partition('\t')[0]==target]
            require(len(selected)==1,'mutation input missing graph row '+target)
            i=selected[0]
            if edit=='omit':del data[i]
            elif edit=='repeat':data.append(data[i])
            elif key=='GraphSubstitute':data[i]='ExtraFormula'+data[i][len(target):]
            else:require(False,'unknown graph mutation')
        tmp=work/(key+'.tsv')
        tmp.write_text('\n'.join([header,*data])+'\n')
        run_one(key,lambda:judge.check_graph_roots(tmp))
    def check(key):
        d=work/key
        d.mkdir()
        if key=='Hash':
            p=d/'source.txt'; p.write_text('intact\n')
            q=d/'test.sha256'; lock.write(q,[p.name])
            s=q.read_text()
            q.write_text(('0' if s[0]!='0' else '1')+s[1:])
            lock.verify(q,[p.name])
        elif key in ('Extra','NoList'):
            (d/'source.txt').write_text('intact\n')
            lock.write(d/'SHA256SUMS',lock.release_files(d))
            if key=='Extra': (d/'unlisted.txt').write_text('extra\n')
            else: (d/'SHA256SUMS').unlink()
            lock.release(d)
        elif key in ('Double','Swap','Accident','Exit','Inconsistent'):
            refusal='assertion failed: self.def_eq(u, v)\n'
            def diagnostic(i):
                return "thread 'thread_"+str(i)+"' (123) panicked at src/tc.rs:1006:71:\n"+refusal
            a='== rejection control wrongtype\n'+diagnostic(0)+diagnostic(1)+'exit 101\n'
            b='== rejection control wrongarg\n'+diagnostic(1)+'exit 101\n'
            if key=='Inconsistent': a=a.replace(refusal,'',1)
            if key=='Exit': b=b.replace('exit 101\n','')
            if key=='Accident': b=b.replace(refusal,'out of memory\n')
            if key=='Swap': a,b=b,a
            p=d/'copy.log'
            p.write_text(a+b+'== statements as printed by nanoda\n')
            counts=judge.export_controls(p.read_text())
            require(counts=={'wrongtype':2,'wrongarg':1},'incorrect multiplicity')
        elif key=='Membership':
            path=folder/'lean4lean-original.names'
            inv=d/'incomplete.names'
            inv.write_text(''.join(n+'\n' for n in path.read_text().splitlines() if n!=PRINCIPAL[0]))
            checked_names.check(folder/'lean4lean-original.log',inv)
        elif key=='Incomplete':
            s=(folder/'signatures.log').read_text()
            judge.inspect_signatures(s.replace("'"+PRINCIPAL[0]+"' depends on axioms:", "'other' depends on axioms:"))
        elif key=='Skipped':
            r=json.loads((folder/'run.json').read_text())
            require('run-nanoda' in r['stages'],'no actual nanoda stage to remove')
            exact_names([n for n in r['stages'] if n!='run-nanoda'],r['stages'],'performed stages')
        else:
            token=secrets.token_hex(16)
            program='pass' if key=='Empty' else 'print("ok")'
            if key=='Failure': program+='; raise SystemExit(7)'
            p=subprocess.run([sys.executable,'-c',program],capture_output=True)
            require(not p.stderr,'invalid diagnostic program')
            f=d/'diagnostic.log'; f.write_bytes(p.stdout)
            r={'name':'diagnostic','session':token,'exit':p.returncode,'length':len(p.stdout),'sha256':sha(f)}
            if key!='Missing': output(r,d/'diagnostic.json')
            if key=='Edit': f.write_bytes(p.stdout+b'!')
            judge.reports(d,['diagnostic'],'new-'+token if key=='Stale' else token)
    for k,_,_ in FILES:
        run_one('Report'+k,lambda:check(k))

def assess(out,work):
    folder=out.parent
    out.mkdir(); work.mkdir()
    require(prepared()==(BASE/'checks/PLAN.tsv').read_text(),'unplanned changes to mutation suite')
    plans={r.key:r for r in plan()}
    (out/'plan.tsv').write_text(prepared())
    rows={}
    def add(key,actual,detail,file):
        require(key in plans and key not in rows,'unplanned or repeated case '+key)
        require(plans[key].expected==actual,'unexpected outcome '+key+' '+actual)
        rows[key]=(*plans[key],actual,detail,file)
    controls(folder,plans,add)
    evidence_tests(folder,out,work,plans,add)
    for key,detail,source,log in variants.experiment(out,work,variants.fixtures()):
        actual='pass' if detail=='accepted' else 'type mismatch'
        add(key,actual,detail+' in logs/mutations/'+source,'logs/mutations/'+log)
    exact_names(rows,plans,'mutation cases')
    data=[rows[key] for key in plans]
    (out/'MUTACIONES.tsv').write_text(tab([*Spec._fields,'actual','diagnosis','evidence'],data))
    summary={'accepted':0,'rejected_as_planned':0,'semantic_proofs':0,'inconclusive':0,'omitted':0,'harness_errors':0}
    for r in plans.values():
        if r.expected=='pass': summary['accepted']+=1
        elif r.expected in ['counterexample','equivalence','separation pair']: summary['semantic_proofs']+=1
        else: summary['rejected_as_planned']+=1
    require(sum(summary.values())==len(plans),'classification error')
    output(summary,out/'counts.json')
    print('MUTATION PLAN OK',len(data),summary)

def main():
    if sys.argv[1:]==['--plan']:
        print(prepared(),end='')
    else:
        require(len(sys.argv)==3,'need report and work directories')
        assess(*map(Path,sys.argv[1:]))
if __name__=='__main__': run(main)
