#!/usr/bin/env python3
"""Cotejo editorial desde las aristas. Sin dependencias fuera de la biblioteca de Python."""
import argparse, csv, gzip, json, re
from collections import Counter
from pathlib import Path
from array import array

def verify(data, graph):
    bad = []
    def check(ok, label):
        if not ok: bad.append(label)
    def rows(path):
        with path.open(encoding='utf-8', newline='') as stream:
            return list(csv.DictReader(stream, delimiter='\t'))
    def digits(text):
        return [int(x.replace(' ','')) for x in re.findall(r'\d+(?: \d{3})*',text)]
    labels = rows(graph/'nodes.tsv')
    names = {r['name']:int(r['id']) for r in labels}
    modules = rows(graph/'modules.tsv')
    provider = {m['module']:m['provider'] for m in modules}
    reported = {r['root']:r for r in rows(graph/'roots.tsv')}
    usage = rows(data/'evidence/alcance.tsv')
    check(list(reported)==[r['declaration'] for r in usage], 'orden de los informes')
    check(len(labels)==len(names) and all(j==int(x['id']) for j,x in enumerate(labels)), 'índices')
    adj = [array('I') for _ in labels]
    roles = Counter()
    with gzip.open(graph/'edges.tsv.gz','rt',encoding='utf-8') as stream:
        check(next(stream).strip()=='from\trole\tto','cabecera')
        for line in stream:
            s, role, t = line.split()
            adj[int(s)].append(int(t))
            roles[role]+=1
    summary=json.loads((graph/'summary.json').read_text())
    check(sum(roles.values())==summary['distinct_edges'],'aristas')
    check(Counter(x['module'] for x in labels)==summary['nodes_by_module'],'nodos por módulo')
    doc=(data/'DEPENDENCIAS.md').read_text()
    table=[line for line in doc.splitlines() if line.startswith('| ')]
    theorem_rows=[line for line in table if line.startswith('| '+chr(96))]
    heads=list(usage[0])[1:]
    check(len(theorem_rows)==len(heads)==14,'catorce columnas')
    closures=[]
    for i,line in enumerate(theorem_rows):
        parts=[p.strip(' *'+chr(96)) for p in line.strip('|').split('|')]
        key='Erdos1167.Certificate.'+parts[0]
        check(key==heads[i],'columna '+key)
        check(parts[1]==(str(2**i) if i<5 else '—'),'bit '+key)
        pending=[names[key]]
        seen=set(pending)
        while pending:
            for t in adj[pending.pop()]:
                if t not in seen:
                    seen.add(t)
                    pending.append(t)
        closures.append(seen)
        kinds=Counter(labels[x]['kind'] for x in seen)
        measured=[len(seen),kinds['thm'],kinds['ind'],kinds['opaque']]
        check(measured==[int(a.replace(' ','')) for a in parts[2:]],'tabla '+key)
        check(measured==[int(reported[key][a]) for a in ['declarations','theorems','inductives','opaques']],'informe '+key)
        check({labels[x]['name'] for x in seen if labels[x]['kind']=='postulate'}=={'propext','Quot.sound','Classical.choice'},'postulados '+key)
        check({labels[x]['name'] for x in seen if labels[x]['kind']=='opaque'}=={'Lean.opaqueId','String.Internal.append'},'opacos '+key)
        check(all((r[key]=='1')==(names[r['declaration']] in seen) for r in usage),'matriz '+key)
    check(all(sum(1<<j for j in range(5) if i in closures[j])==int(v['roots_bitmask']) for i,v in enumerate(labels)), 'máscaras')
    def sizes(a,b): return [len(a-b),len(a&b),len(b-a)]
    pos,neg,finite,limit=map(closures.__getitem__,[2,3,7,11])
    def row_counts(ind):
        buckets=Counter((k in pos,k in neg) for k in ind)
        return [buckets[True,False],buckets[False,True],buckets[True,True],buckets[False,False],len(ind)]
    parts=['project','Jensen','YesMetaZFC','mathlib','lean4','batteries',None]
    for name,row in zip(parts,table[-7:],strict=True):
        ids=[i for i,n in enumerate(labels) if not name or provider[n['module']]==name]
        check(row_counts(ids)==digits(row),'distribución '+str(name))
    for k in (3,7,11):
        check(all(names[n] not in closures[k] for n in ['Puente.Founded','Puente.StableOmega','Erdos1167.FO.CohenSupercompact']), 'fundación o puente externo '+heads[k])
        check(names['Puente.Mag.Levels.triples_magidor'] in closures[k], 'ternas '+heads[k])
        check(all(provider[labels[i]['module']] not in ('Jensen','YesMetaZFC') for i in closures[k]),'bibliotecas '+heads[k])
    check(names['Erdos1167.Certificate.SC'] not in pos|finite|limit,'premisa SC')
    check(names['Erdos1167.Certificate.Local.Hyp'] not in finite,'premisa local')
    check(names['Puente.Bounded.Slice.smaller'] not in set.union(*closures),'separación y resultados conjuntos')
    for k in (8,9,10):
        p=Counter(provider[labels[i]['module']] for i in closures[k])
        check(p['Jensen']==1 and p['YesMetaZFC']==806,'dependencias de GCH '+heads[k])
    a,b,c=sizes(finite,neg)
    e,f,g=sizes(finite,limit)
    print('Grado finito y SC, exclusivas de la primera, comunes y exclusivas de la segunda',a,b,c)
    print('Grado finito y límite fuerte', e,f,g)
    print('Positiva con grado finito, límite fuerte y SC',*[sizes(pos,z) for z in [finite,limit,neg]])
    phrase=lambda s:next(line for line in doc.splitlines() if line.startswith(s))
    check(digits(phrase('- '+chr(96)+'Finite.negative'))==[b,a,c,f,e,g],'intersecciones de las negativas')
    check(digits(phrase('- La consistencia positiva comparte'))==[len(pos&finite)],'intersección con el grado')
    check(digits(phrase('Se comparan las dos'))==[4,8,len(pos&neg)],'intersección de las originales')
    first=set.union(*closures[:5])
    per=Counter(provider.values())
    counts=[len(first),len(labels)-len(first),len(summary['nodes_by_module']),len(provider),per['project'],per['YesMetaZFC']+per['Jensen'],per['mathlib'],per['lean4'],per['batteries']]
    check(digits(phrase('La unión de los cinco'))==counts[:2]+[0]+counts[2:]+[256],'cómputo de módulos')
    check(digits(phrase('Los archivos completos están'))==[summary['raw_references'],sum(roles.values()),roles['type'],roles['value'],sum(x['instance']=='true' for x in labels),sum(x['class']=='true' for x in labels)],'referencias e instancias')
    html=(data/'MAPA.html').read_text()
    bars=[s for s in html.splitlines() if 'class="bars"' in s]
    check(len(bars)==3,'tres diagramas')
    for line,minus in zip(bars,[finite,limit,neg],strict=True):
        check(list(map(int,re.findall(r'flex:(\d+)',line)))==sizes(pos,minus),'proporciones del gráfico')
        check([int(t.replace('\u202f','')) for t in re.findall(r'<b>([\d\u202f]+)</b>',line)]==sizes(pos,minus),'rotulación del gráfico')
    if bad: raise ValueError('Discrepancias en '+', '.join(bad))
    print('CIFRAS OK',len(closures),'cierres,',len(usage),'filas,',len(labels),'nodos,',sum(roles.values()),'referencias distintas,',len(modules),'módulos')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directorio',nargs='?',type=Path,default=Path(__file__).resolve().parents[1]/'1167')
    parser.add_argument('--grafo',type=Path)
    opt=parser.parse_args()
    verify(opt.directorio,opt.grafo or opt.directorio/'logs/graph')

