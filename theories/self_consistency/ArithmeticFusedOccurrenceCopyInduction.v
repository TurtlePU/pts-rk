(** Bounded simultaneous reconstruction of all strict descendants.
    Activation identifies a source occurrence or a guarded copy. At a
    child one can either exhibit its earlier certificate or continue
    with its activation. Every recursive call is made by EA induction
    at the actual ranked child. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedCompactRows
 ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepInduction ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyTreeBuild ArithmeticFusedOccurrenceCopyStructural
 ArithmeticFusedOccurrenceCopyOutput ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation mapped:=ArithmeticRankedOccurrenceInduction.mapped.
Definition pack w (p a:fs)(i:nat):=match i with 0|1|2|3=>pars p i|S(S(S(S j)))=>if Nat.ltb j w then a j else p(j-w) end.
Definition observer w (e:fs) i:=e(4+(w+i)).
Lemma recover w p a i:observer w(pack w p a)i=p i.
Proof. unfold observer,pack;cbn [Nat.add];assert (no:(w+i <? w)=false) by (apply Nat.ltb_ge;lia);rewrite no;f_equal;lia. Qed.
Lemma pack_ren w p a f i:ren f(pack w p a)i=pack w(ren f p)(ren f a)i.
Proof. destruct i as [|[|[|[|j]]]];first[reflexivity|apply ArithmeticUniformStampObservers.rank_ren|unfold ren,pack;destruct (Nat.ltb j w);reflexivity]. Qed.
Definition point Q A w e d n t l g h:=Imp(test A e d n t l g h)(good Q(observer w e)n t l).
Definition motive Q A w:=ArithmeticRankedOccurrenceInduction.Motive (point Q A w)
 (fun e d n t l g h=>ltac:(apply bounded_imp;[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply ArithmeticFusedOccurrenceCopyTreeLive.good_bounded]))
 (fun e z d n t l g h E=>ltac:(unfold point;rewrite (ArithmeticRankedOccurrenceInduction.test_ext _ e z _ _ _ _ _ _ E);f_equal;apply ArithmeticFusedOccurrenceCopyTreeLive.good_ext;intro i;apply E))
 (fun e d n t l g h f=>ltac:(unfold point;cbn [rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticFusedOccurrenceCopyTreeLive.good_ren;reflexivity))
 (fun e d n t l g h f=>ltac:(unfold point;cbn [subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticFusedOccurrenceCopyTreeLive.good_sub;reflexivity)).
Definition child Q A e p d n t l g h:=Or(good Q p n t l)(test A e d n t l g h).
Definition header G Q p (b v:bool)(s:fs):Type:=
 if b then if v then derives G(answers Q p(s 1)(source(Binder true)s)(stamp(Binder true)s)(source(Binder true)s)(stamp(Binder true)s)) else unit
 else derives G(key Q true p(s 1)(s 2)(s 4)(s 7)(s 10)).
Definition layer G Q A w p a b v s:Type:=let e:=pack w p a in let k:=shape b v in
 (derives G(And(child Q A e p(s 0)(s 1)(s 2)(s 4)(s 6)(first_flag k s))
 (child Q A e p(s 0)(next(node k)(s 1))(s 3)(s 5)(s 7)(second_flag k s))) * header G Q p b v s)%type.
Definition coverage G Q A w p a:=forall K f b v s, ext G K f->
 let e:=pack w(ren f p)(ren f a) in let k:=shape b v in
 derives K(entry(pars(ren f p))(s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k))->
 derives K(constraints k s)->data K k(pars(ren f p))s->
 derives K(test A e(s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k))->
 layer K Q A w(ren f p)(ren f a)b v s.
Definition use_child G Q A w p a d n t l g h
 (I:derives G(point Q A w(pack w p a)d n t l g h))(E:derives G(child Q A(pack w p a)p d n t l g h)):derives G(good Q p n t l).
Proof.
 unfold point in I;rewrite (ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ p _ _ _ (recover w p a)) in I.
 eapply or_elim;[exact E|apply here|eapply imp_elim;[apply under;exact I|apply here]].
Defined.
Definition level G Q A w p a b v s
 (T:derives G(entry(pars p)(s 0)(s 1)(source(shape b v)s)(stamp(shape b v)s)(grade(shape b v)s)(flag(shape b v))))
 (D:data G(shape b v)(pars p)s)(I:mapped G(motive Q A w)(shape b v)(pack w p a)s)
 (E:layer G Q A w p a b v s):derives G(good Q p(s 1)(source(shape b v)s)(stamp(shape b v)s)).
Proof.
 destruct E as [kids seed];eapply (ArithmeticFusedOccurrenceCopyOutput.node G Q p b v s);[exact T| |exact D|].
 - destruct b,v;first[exact seed|apply ArithmeticFusedOccurrenceCopyStructural.no_edge;discriminate].
 - split.
   + destruct b,v;destruct I as [lt rt];apply and_intro;eapply (use_child G Q A w p a);first[exact lt|exact rt|exact(and_left _ _ _ kids)|exact(and_right _ _ _ kids)].
   + destruct b;[exact tt|exact seed].
Defined.
Theorem run G Q A w p a d n t l g h (M:derives G(model_at(pars p)))(O:derives G(entry(pars p)d n t l g h))
 (C:coverage G Q A w p a)(on:derives G(test A(pack w p a)d n t l g h)):derives G(good Q p n t l).
Proof.
 pose (e:=pack w p a).
 assert (algebra:ArithmeticRankedOccurrenceInduction.algebra G(motive Q A w)e).
 { intros K f mv;eapply (ArithmeticRankedOccurrenceInduction.local_ext K(motive Q A w)(pack w(ren f p)(ren f a)));[intro j;symmetry;apply pack_ren|].
   set(pf:=ren f p);set(af:=ren f a);set(E:=pack w pf af).
   intros k s D N T L V H size ed en et el eg eh tests inputs ih target.
   eapply (ArithmeticUniformSweepInduction.move K(motive Q A w) E(s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k)D N T L V H ed en et el eg eh).
   change (derives K(Imp(test A E(s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k))(good Q(observer w E)(s 1)(source k s)(stamp k s)))).
   rewrite (ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ pf _ _ _ (recover w pf af)).
   assert (row:derives K(entry(pars pf)(s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k))).
   { eapply ArithmeticFactTransport.transport;[|exact target];repeat first[split|apply symmetry;assumption|exact tt]. }
   apply imp_intro;set(F:=test A E(s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k));set(J:=F::K).
   assert (extended:ext G J f) by (intros B deriv;apply under;exact (mv _ deriv)).
   destruct k as [v|v|v].
   - pose (bounds:=fun i=>ArithmeticRankedCompactRows.field K(pars pf)(s 0)(s 1)(source(Leaf v)s)(stamp(Leaf v)s)(grade(Leaf v)s)(flag(Leaf v))i row).
     destruct v;eapply ArithmeticFusedOccurrenceCopyTreeBuild.leaf;apply under,and_intro;first[exact(bounds 1)|apply and_intro;[exact(bounds 2)|exact(bounds 3)]].
   - change (data K(shape true v)(pars pf)s) in inputs;pose (inputJ:=ltac:(destruct v;destruct inputs as [x y];split;apply under;assumption):data J(shape true v)(pars pf)s).
     eapply (level J Q A w pf af true v s);[apply under;exact row|exact inputJ|destruct ih;split;apply under;assumption|].
     eapply (C J f true v s extended);[apply under;exact row|apply under;exact tests|exact inputJ|apply here].
   - change (data K(shape false v)(pars pf)s) in inputs;pose (inputJ:=ltac:(destruct v;destruct inputs as [x y];split;apply under;assumption):data J(shape false v)(pars pf)s).
     eapply (level J Q A w pf af false v s);[apply under;exact row|exact inputJ|destruct ih;split;apply under;assumption|].
     eapply (C J f false v s extended);[apply under;exact row|apply under;exact tests|exact inputJ|apply here]. }
 pose proof (ArithmeticRankedOccurrenceInduction.run G(motive Q A w)e d n t l g h M algebra O) as outcome.
 change (derives G(point Q A w e d n t l g h)) in outcome;unfold point in outcome;rewrite (ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ p _ _ _ (recover w p a)) in outcome;exact (imp_elim _ _ _ outcome on).
Qed.
End ArithmeticFusedOccurrenceCopyInduction.
Print Assumptions ArithmeticFusedOccurrenceCopyInduction.run.
