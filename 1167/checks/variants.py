"""Independent, typed consumer fixtures. A change must fail exactly at the comparison.
Names within each fixture are scoped to a disposable namespace."""
from typing import NamedTuple
from protocol import require

class Case(NamedTuple):
    key: str
    group: str
    what: str
    source: str
    expected: str
    check: str

HEADER="""import Enlace.Todos
import Transfer.Sanity
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
universe u
"""

def fixtures():
    out=[]
    def pair(group, key, checks, template, pred, *, params='', type_='Prop', use='', opens='',
             app=False):
        if not app:
            base=f'{opens}\ndef copy {params} : {type_} :=\n  {{body}}\n'
            copy='copy.{u}' if key in ['S','Local'] else 'copy'
            point=f'example {params} : ({pred}) = ({copy} {use}) := rfl'
        else:
            base=f'{opens}\ndef claim {params} : Prop :=\n  {{body}}\n'
            point=f'example {params} : claim {use} := @{pred}'
        if key=='FinN':
            base=base.replace('def claim','abbrev claim')
            point=point.replace(':= @',':= by with_reducible exact @')
        def case(tag, what, body, valid):
            name='Probe'+key+tag
            src='namespace '+name+'\n'+base.replace('{body}',body)+'\n'+point+'\nend '+name+'\n'
            src+='#check @'+name+('.claim' if app else '.copy')+'\n'
            out.append(Case(key+tag,group,what,src,'pass' if valid else 'type mismatch',point))
        case('Base','unchanged consumer',template,True)
        for tag,what,a,b,*ok in checks:
            require(template.count(a)==1,'ambiguous edit for '+key+tag)
            case(tag,what,template.replace(a,b),bool(ok and ok[0]))
    opens='open Cardinal Ordinal Set Combinatorics'
    hi='cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ (fun α => κ α + 1)'
    lo='cardinalPartitionRel lam r γ κ'
    line='∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam →\n  ∀ (γ : Ordinal.{u}), 2 ≤ γ →'
    spec=('∀ (r : ℕ), 2 ≤ r →\n  '+line+'\n  ∀ (κ : γ.ToType → Cardinal.{u}), (∀ α, (r : Cardinal.{u}) < κ α) →\n    '+hi+' →\n    '+lo)
    pair('statement','S',[
        ('Colours','drop the lower bound on γ','2 ≤ γ →',''),
        ('Weak','allow a target of size r','< κ α','≤ κ α'),
        ('NoBound','delete the target bound','(∀ α, (r : Cardinal.{u}) < κ α) →',''),
        ('Degree','use r in the upper arrow','(r + 1) γ','r γ'),
        ('Reverse','reverse the implication',hi+' →\n    '+lo,lo+' →\n    '+hi),
        ('Successor','replace cardinal addition by successor cardinal','κ α + 1','Order.succ (κ α)'),
        ('Ordinal','ordinal successor then take size (same semantics, different computation)','κ α + 1','((κ α).ord + 1).card'),
        ('Permutation','commute two independent universal blocks',line,'∀ (γ : Ordinal.{u}), 2 ≤ γ → ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam →'),
        ('Finite','restrict to finitely many colours','2 ≤ γ →','2 ≤ γ → γ < Ordinal.omega0 →'),
        ('Infinite','restrict to infinite targets','< κ α) →','< κ α) → (∀ α, ℵ₀ ≤ κ α) →'),
        ('Spacing','whitespace only','(r + 1)','( r   + 1 )',True),
        ('Name','rename a bound variable','fun α => κ α + 1','fun i => κ i + 1',True),
        ('Comment','inert comment','ℵ₀ ≤ lam','ℵ₀ /- lower bound -/ ≤ lam',True)
    ],spec,'Erdos1167.Statement.{u}',opens=opens)
    homo='∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → f ⟨s,hs⟩ = i'
    rel='∀ A : Type u, #A = μ → ∀ f : {s : Finset A // s.card = r} → γ.ToType,\n    ∃ (i : γ.ToType) (H : Set A), #H = ν i ∧ '+homo
    pair('colour','A',[
        ('Other','separate size index from colour index','#H = ν i','(∃ j, #H = ν j)'),
        ('NoHom','erase the colour test',homo,'True'),
        ('Lower','allow at least the requested size (equivalence needs proof)','#H = ν i','ν i ≤ #H')
    ],rel,'cardinalPartitionRel μ r γ ν',opens=opens,
      params='(μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u}) (ν : γ.ToType → Cardinal.{u})',use='μ r γ ν')
    logic='open OAI.PartitionConsistency OAI.PartitionConsistency.Formula'
    T='(SetLanguage.ZF ∪ {SetLanguage.AC} : Theory)'
    SC='Erdos1167.Certificate.SC'
    Q='Erdos1167.FO.Q'
    neg='(Formula.imp '+Q+' Formula.bot)'
    t0='Consistent '+T
    plus='Consistent ('+T+' ∪ {'+Q+'})'
    minus='Consistent ('+T+' ∪ {'+neg+'})'
    sup='Consistent ('+T+' ∪ {'+SC+'})'
    transitive=('(∃ M : Set ZFSet.{0}, M.Nonempty ∧ M.Countable ∧ '
                '(∀ a ∈ M, ∀ b ∈ a, b ∈ M) ∧ Models (fun a b : M => a.val ∈ b.val) '+T+')')
    cert='Erdos1167.Certificate.'
    pair('theory','T',[
        ('Choice','remove AC in the base',t0,'Consistent SetLanguage.ZF'),
        ('Different','replace base with one axiom',t0,'Consistent ({SetLanguage.AC} : Theory)'),
        ('Back','reverse relative consistency',t0+' → '+plus,plus+' → '+t0),
        ('Strong','add SC to the positive premise',t0,sup),
        ('Transitive','require a transitive set model',t0,transitive),
        ('Free','test consistency at zero variables only',t0,'(¬ Derives ('+T+'.at 0) Formula.bot)')
    ],t0+' → '+plus,cert+'positive_relative_consistency',opens=logic,app=True)
    pair('consistency','N',[
        ('Sentence','change the negated sentence',neg,'(Formula.imp '+SC+' Formula.bot)'),
        ('Sign','change polarity',neg,Q),
        ('Ambient','add the old ambient Cohen hypothesis',sup,'Erdos1167.FO.CohenSupercompact.{0} → '+sup),
        ('NoSC','infer the negative conclusion from bare consistency',sup,t0)
    ],sup+' → '+minus,cert+'negative_relative_consistency',opens=logic,app=True)
    pair('consistency','J',[
        ('Split','give each branch a separate premise',plus+' ∧ '+minus,plus+' ∧ ('+sup+' → '+minus+')'),
        ('Forget','drop the negative branch',plus+' ∧ '+minus,plus)
    ],sup+' → '+plus+' ∧ '+minus,cert+'joint_relative_consistency',opens=logic,app=True)
    refute='(¬ Derives '+T+' '+neg+')'
    proof='(¬ Derives '+T+' '+Q+')'
    pair('consistency','I',[
        ('Both','replace joint nonderivability by disjunction',' ∧ ',' ∨ '),
    ],sup+' → '+proof+' ∧ '+refute,cert+'independence_of_zfc',opens=logic,app=True)
    pair('consistency','R',[
        ('Other','change nonrefutability into unprovability',refute,proof)
    ],t0+' → '+refute,cert+'positive_nonrefutability',opens=logic,app=True)
    schem='∀ {M : Type u} {E : M → M → Prop}, Erdos1167.Certificate.Internal.ZFC E → '
    for field,off,end in [
      ('sep','1','∃ b, ∀ x, E x b ↔ E x a ∧ Realize E (Fin.snoc v x) φ'),
      ('repl','2','(∀ x, E x a → ∃ y, Realize E (Fin.snoc (Fin.snoc v x) y) φ ∧ '
        '∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) φ → z = y) → '
        '∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Realize E (Fin.snoc (Fin.snoc v x) y) φ')]:
        arity='∀ {m} (φ : Formula (m + '+off+')) (v : Fin m → M)'
        pair('theory',field.capitalize(),[
            ('Zero','allow parameter-free instances only',arity,'∀ (φ : Formula '+off+') (v : Fin 0 → M)')
        ],schem+arity+' (a : M), '+end,cert+'Internal.ZFC.'+field,opens=logic,app=True)
    sm=logic+' OAI.PartitionConsistency.SetLanguage Erdos1176.Sent\nopen Erdos1167.Certificate Erdos1167.Certificate.Measure'
    pair('supercompactness','Measure',[
        ('Fine','omit fineness','((fine X U).conj (normal X U))','(normal X U)'),
        ('Normal','omit diagonal closure','((fine X U).conj (normal X U))','(fine X U)'),
        ('Complete','omit completeness','(complete K U).conj','Formula.conj (.imp .bot .bot)'),
        ('Bound','allow a second size bound from X','(small K U)','((small K U).disj (small X U))'),
        ('Proper','permit an improper measure','(ultra P U).conj','Formula.conj (.imp .bot .bot)')
    ],'(ultra P U).conj ((complete K U).conj ((small K U).conj ((fine X U).conj (normal X U))))',
       'onSet K X P U',params='{n : ℕ} (K X P U : Fin n)',use='K X P U',type_='Formula n',opens=sm)
    body='(.ex ((Erdos1167.FO.isPow 2 1).conj (.ex (onSet 0 1 2 3))))'
    pair('supercompactness','Scope',[
        ('Small','restrict the support quantifier to smaller sets',body,'((injects 0 1).neg.imp '+body+')')
    ],'rename ![K] (.all '+body+' : Formula 1)','Measure.global K',
      params='{n : ℕ} (K : Fin n)',use='K',type_='Formula n',opens=sm)
    pair('supercompactness','Large',[
        ('Count','remove uncountability','(injects 0 1).neg.conj','Formula.conj (.imp .bot .bot)'),
        ('Hidden','insert the conclusion into the hypothesis','Measure.global 0','(Measure.global 0).conj (rename Fin.elim0 Erdos1167.FO.Q.neg)')
    ],'.ex (.ex ((isOmega 1).conj ((injects 0 1).neg.conj (Measure.global 0))))',SC,type_='Sentence',opens=sm)
    pair('supercompactness','Local',[
        ('Limit','replace successor of beth omega with the limit','Order.succ (bethOmega #L)','bethOmega #L')
    ],'∃ (K L B : Type u) (_ : LinearOrder K) (_ : LinearOrder L) (D : Systems K L B), '
      '(PhiV K L B D).Holds ∧ SupercompactUpTo (Order.succ (bethOmega #L)) L',
      'Erdos1167.FO.CohenSupercompact.{u}',opens='open Cardinal Erdos1167 Erdos1167.Fm Erdos1167.FO')
    po='open Puente OAI.PartitionConsistency.ForcingQuotient'
    cond='{M : Type} [SetModel M] {P : Type} [Cod M P] [Small M P] [Preorder P] [DfOrder M P]'
    gen='(G : GenericFilter P) [Fact (Gen M G)]'
    pair('supercompactness','Preserve',[
        ('Ground','quantify only over checked supports',
        '∀ X : Type, ∀ [Cod (Ext M G) X] [Small (Ext M G) X], Ic.mk (Ext M G) X ≤ r → Supports k X',
        '∀ X : Type, ∀ [Cod M X] [Small M X], Ic.mk (Ext M G) (Ck M G X) ≤ r → Supports k (Ck M G X)')
    ],'Ic.omega (Ext M G) < k ∧ ∀ X : Type, ∀ [Cod (Ext M G) X] [Small (Ext M G) X], Ic.mk (Ext M G) X ≤ r → Supports k X',
      'PartialSC k r',params=cond+' '+gen+' (k r : Ic (Ext M G))',use='G k r',opens=po)
    pair('Cohen','Corr',[
        ('Global','replace local agreement by global agreement','∀ q ≤ p,','∀ q,'),
        ('Current','forget all stronger conditions','∀ q ≤ p, ∀ x s, (c.row x).Val q s ↔ Entry q τ x s',
            '∀ x s, (c.row x).Val p s ↔ Entry p τ x s')
    ],'∀ q ≤ p, ∀ x s, (c.row x).Val q s ↔ Entry q τ x s','Corresponds p c τ',opens=po+' Puente.Tables',
       params=cond+' {X S : Type} [Cod M X] [Small M X] [Cod M S] [Small M S] (p : P) (c : Table M P X S) (τ : M)',use='p c τ')
    pair('Cohen','Name',[
        ('Dense','replace dense decision with immediate decision','∃ q ≤ p, ∃ s, τ.forces q s','∃ s, τ.forces p s')
    ],'∀ {P : Type u} [Preorder P] {S : Type u} (τ : Erdos1167.PName P S), ∀ p : P, ∃ q ≤ p, ∃ s, τ.forces q s',
      'Erdos1167.PName.dense',app=True)
    pair('Cohen','New',[
        ('Old','admit only functions represented by a ground function',
         '∀ F : New M G X S,','∀ F : New M G X S, (∃ h : Fn M X S, ∀ x, dn (F (up x)) = h x) →')
    ],'∀ '+cond+' {X S : Type} [Cod M X] [Small M X] [Cod M S] [Small M S] '
       '{G : GenericFilter P} [Fact (Gen M G)] [Countable M], ∀ F : New M G X S, '
       '∃ (τ : M) (p : P) (c : Table M P X S), '
       'Gm G p ∧ Typed X S p τ ∧ (cd F : Ext M G) = vl G τ ∧ ∀ x s, c.Hit G x s ↔ s = dn (F (up x))',
       'Puente.Tables.onto',opens=po+' Puente.Tables',app=True)
    pair('Magidor','Triple',[
        ('Few','restrict the family of allowed colourings','Symmetric3 F','allowed F → Symmetric3 F'),
        ('Size','demand only a smaller witness','l ≤ num M p','num M p ≤ l'),
        ('NoFour','remove the alternative of a monochromatic four-set','NoFour F o →','')
    ],'∀ F : X → X → X → S, Df M (fun z : X × X × X => F z.1 z.2.1 z.2.2) → '
       'Symmetric3 F → NoFour F o → ∃ p : X → Prop, Df M p ∧ l ≤ num M p ∧ '
       '∀ x y z, p x → p y → p z → x < y → y < z → F x y z = o',
       'Triples l X o',opens=po,params='{M : Type} [SetModel M] (l : Ic M) (X : Type) [Cod M X] [Small M X] '
       '[LinearOrder X] {S : Type} [Cod M S] (o : S) (allowed : (X → X → X → S) → Prop)',use='l X o allowed')
    pair('Magidor','Cof',[
        ('Small','replace the new cofinality by omega','target G χ','Ic.omega (Ext M G)'),
        ('Large','replace the new cofinality by the lifted cardinal','target G χ','target G k')
    ],'∀ {M : Type} [SetModel M] [Countable M] {k χ : Ic M} {c : Mag.Sequence k χ} (G : GenericFilter c.Forcing) '
      '[Fact (Gen M G)], χ.Regular → (target G k).cf = target G χ','Puente.Mag.Sequence.cof',opens=po,app=True)
    pair('Magidor','Joint',[
        ('Weak','permit equality with the continuum','(Ic.omega M).exp <','(Ic.omega M).exp ≤'),
        ('Strong','lose the strict strong limit bound','i.exp < Ic.mk M L','i.exp ≤ Ic.mk M L'),
        ('Power','drop the embedding size comparison','Ic.mk M X ≤ (Ic.mk M L).exp ∧','')
    ],'∃ (L : Type) (_ : Cod M L) (_ : Small M L) (_ : LinearOrder L) (_ : IWO M L), '
      '(Ic.mk M L).Singular ∧ (Ic.omega M).exp < (Ic.mk M L).cf ∧ '
      '(∀ i, i < Ic.mk M L → i.exp < Ic.mk M L) ∧ NoPairs M L (Om.zero (M := M)) ∧ '
      '∃ (X : Type) (_ : Cod M X) (_ : Small M X) (_ : LinearOrder X) (_ : IWO M X), '
      'Ic.mk M X ≤ (Ic.mk M L).exp ∧ Triples (Ic.mk M L) X (Om.zero (M := M))',
      'Counterexample M',params='(M : Type) [SetModel M]',use='M',opens=po)
    cutoff='Ordinal.type (α := C α) (· < ·) < Ordinal.lift.{u + 1} κ.ord'
    coh='∀ β < α, LimOf β (C α) → C β = C α ∩ Iio β'
    pair('Jensen','Square',[
        ('Coherence','erase coherence',coh,'True'),
        ('Size','compare cardinalities non-strictly instead of strict order type',cutoff,
        '(Ordinal.type (α := C α) (· < ·)).card ≤ Cardinal.lift.{u + 1} κ'),
        ('Order','relax the order cutoff',cutoff,cutoff.replace(' < Ordinal',' ≤ Ordinal'))
    ],'∃ C : Ordinal.{u} → Set Ordinal.{u}, ∀ α < (Order.succ κ).ord, Order.IsSuccLimit α → '
       '(C α ⊆ Iio α ∧ (∀ β < α, ∃ γ ∈ C α, β < γ) ∧ ∀ β < α, LimOf β (C α) → β ∈ C α) ∧ '
       '(α.cof < κ → '+cutoff+') ∧ '+coh,'JensenSquare κ',
       params='(κ : Cardinal.{u})',use='κ',opens='open Set Erdos1167.Textbook')
    internal='OAI.PartitionConsistency.Formula.Realize (SetModel.E (M := M)) Fin.elim0 Enlace.BoxAll'
    pair('Jensen','Walk',[
        ('External','replace the internal hypothesis by ambient square',internal,
          '(∀ κ : Cardinal.{0}, Erdos1167.Textbook.JensenSquare κ)')
    ],'∀ {M : Type} [SetModel M], '+internal+' → ∀ (k : Ic M), Ic.omega M ≤ k → Walk.Square k',
       'Puente.Enlace.walks',opens=po,app=True)
    deg=cert+'Finite.Degree '
    weak='Consistent ('+T+' ∪ {'+deg+'18})'
    pair('finite','FinN',[
        ('Before','lower the degree by one',deg+'18',deg+'17'),
        ('After','raise the degree by one',deg+'18',deg+'19'),
        ('Notation','preserve the same height under natural addition',deg+'18',deg+'(17 + 1)',True),
        ('Remove','use bare consistency',weak,t0)
    ],weak+' → Consistent ('+T+' ∪ {Erdos1167.FO.Q.neg})',cert+'Finite.negative',opens=logic,app=True)
    gap='(Formula.imp Puente.Enlace.CHall Formula.bot)'
    pair('finite','Remain',[
        ('Forget','forget the preserved supercompact',SC+'} ∪ {'+neg,neg),
        ('Fail','retain global GCH instead of its negation',gap,'Puente.Enlace.CHall')
    ],sup+' → Consistent ('+T+' ∪ {'+SC+'} ∪ {'+neg+'} ∪ {'+gap+'})',
       cert+'Finite.retained',opens=logic,app=True)
    pair('finite','ReadD',[
        ('Exp','replace the nth support by the next one','^[n] κ','^[n+1] κ'),
        ('Full','replace local by full supercompactness',
         'Cardinal.IsLambdaSupercompact κ ((fun x : Cardinal.{u} => 2 ^ x)^[n] κ)',
         'Cardinal.IsSupercompact κ'),
        ('Count','allow a countable critical point','ℵ₀ < κ','ℵ₀ ≤ κ')
    ],'∀ n : ℕ, Formula.Realize ZFUniverse.E.{u} Fin.elim0 ('+deg+'n) ↔ '
        '∃ κ : Cardinal.{u}, ℵ₀ < κ ∧ Cardinal.IsLambdaSupercompact κ '
        '((fun x : Cardinal.{u} => 2 ^ x)^[n] κ)',
       cert+'Finite.faithful',opens=logic+' Cardinal',app=True)
    small='Consistent ('+T+' ∪ {'+deg+'d})'
    pair('finite','Apart',[
        ('Short','shorten the proved separation distance','d+3 ≤ e','d+2 ≤ e'),
        ('Theory','move the degree into the conclusion theory',deg+'d}) ('+deg+'e)',deg+'e}) ('+deg+'d)'),
    ],'∀ d e : ℕ, d+3 ≤ e → '+small+' → ¬ Derives ('+T+' ∪ {'+deg+'d}) ('+deg+'e)',
       cert+'Finite.not_higher',opens=logic,app=True)
    pair('finite','GapSize',[
        ('Step','omit one degree on the input side','(d+1)','d'),
        ('Lower','use a different cutoff','17 ≤ d','16 ≤ d'),
        ('Upper','assert survival of a higher supercompact','Profile False','Profile True')
    ],'∀ d : ℕ, 17 ≤ d → Consistent ('+T+' ∪ {'+deg+'(d+1)}) → '
       '∃ (M : Type) (_ : Puente.SetModel M) (_ : Countable M), Puente.Bounded.Finite.Profile False d M',
       cert+'Finite.profile',opens=logic,app=True)
    require(len({c.key for c in out})==len(out),'duplicate case')
    return out

def render(cases):
    s=HEADER
    lookup={}
    for c in cases:
        require(c.source.count(c.check)==1,'missing comparison')
        lookup[c.key]=(s+c.source.split(c.check)[0]).count('\n')+1
        s+=c.source
    return s+'end\n',lookup

def experiment(folder,work,cases):
    import json,subprocess
    from protocol import BASE,sha,output
    summary=[]
    for label,valid in [('valid',True),('changed',False)]:
        batch=[c for c in cases if (c.expected=='pass')==valid]
        if not batch: continue
        src,lines=render(batch)
        task=work/label
        task.mkdir()
        subject=task/'Copies.lean'
        subject.write_text(src)
        (folder/(label+'.txt')).write_text(src)
        switch=['-DautoImplicit=false','-DrelaxedAutoImplicit=false','--json']
        # Use the project toolchain on a disposable file outside of all module directories.
        lean=BASE/'lean'
        p=subprocess.run(['lake','env','lean',*switch,str(subject)],cwd=lean,capture_output=True,text=True)
        log=folder/(label+'.jsonl')
        def redact(s):
            return s.replace(str(task)+'/','').replace(str(BASE),'$ROOT')
        log.write_text(redact(p.stdout))
        diagnostics=redact(p.stderr)
        output({'command':['lake','env','lean',*switch,'$TASK/Copies.lean'],
                'source_sha256':sha(subject),'log_sha256':sha(log),'lines':lines,
                'status':p.returncode,'stderr':diagnostics},folder/(label+'.json'))
        require(p.returncode==(0 if valid else 1) and not diagnostics,
                f'unexpected status or stderr in {label} subprocess ({p.returncode}): '+diagnostics[:180])
        messages=[json.loads(s) for s in log.read_text().splitlines() if s]
        errors=[m for m in messages if m['severity']=='error']
        info=[m for m in messages if m['severity']=='information']
        require(len(info)==len(batch) and len(errors)+len(info)==len(messages),'missing checks or unexpected messages in '+label)
        for c in batch:
            symbol=c.source.rstrip().split('#check @')[-1]
            require(sum(m['pos']['line']==lines[c.key]+2 and m['data'].lstrip('@').startswith(symbol) for m in info)==1,
                    'missing elaborated fixture '+c.key)
        used=set()
        for c in batch:
            line=lines[c.key]
            expected_col=c.check.index(':= ')+3
            if c.key.startswith('FinN'): expected_col=c.check.index('exact @')
            here=[(n,m) for n,m in enumerate(errors) if m['pos']['line']==line]
            detail='accepted'
            if not valid:
                require(len(here)==1,'missing or duplicate comparison error '+c.key)
                k,m=here[0]
                used.add(k)
                require(m['pos']['column']==expected_col and m['data'].startswith('Type mismatch') and
                        'has type' in m['data'] and 'is expected to have type' in m['data'],
                        f'inconclusive comparison {c.key} at {line} '+str(m['pos'])+' '+m['data'][:160])
                detail='Type mismatch at comparator'
            summary.append((c.key,detail,label+'.txt#L'+str(line),label+'.jsonl' if not valid else label+'.json'))
        require(len(used)==len(errors),'additional errors in '+label+': '+str([m['pos'] for i,m in enumerate(errors) if i not in used][:10]))
    return summary
