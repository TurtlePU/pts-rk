(** Build a certificate on a chosen ranked output. A leaf is complete.
    A binary node uses only certificates on its two strictly smaller
    raw subterms and, at an application, the query on its actual operator. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction
 ArithmeticRankedSubstitutionNodeData ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepInduction
 ArithmeticFusedOccurrenceCopyPrices ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyStructural ArithmeticFusedOccurrenceCopyTreeBuild
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyUniform ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyOutput.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers. Local Abbreviation responds:=ArithmeticFusedOccurrenceCopyRequests.responds.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopyTreeBuild.rooms.
Definition self Q:=ArithmeticRankedOccurrenceInduction.Motive (fun p _ n t l _ _=>responds Q true p n t l t l)
 (fun p d n t l g h=>ArithmeticFusedOccurrenceCopyRequests.responds_bounded Q true p n t l t l)
 (fun p q d n t l g h E=>ArithmeticFusedOccurrenceCopyRequests.responds_ext Q true p q n t l t l E)
 (fun p d n t l g h f=>ArithmeticFusedOccurrenceCopyRequests.responds_ren Q true p n t l t l f)
 (fun p d n t l g h f=>ArithmeticFusedOccurrenceCopyRequests.responds_sub Q true p n t l t l f).
Definition children G Q p b v (s:fs):Type:=
 (derives G(And(good Q p(s 1)(s 2)(s 4))(good Q p(next(node(shape b v))(s 1))(s 3)(s 5))) *
 (if b then unit else derives G(key Q true p(s 1)(s 2)(s 4)(s 7)(s 10))))%type.
Definition branches G Q p d n t l g h:=forall K f b v s,ext G K f->
 derives K(Eq(s 0)(rn f d))->derives K(Eq(s 1)(rn f n))->derives K(Eq(source(shape b v)s)(rn f t))->derives K(Eq(stamp(shape b v)s)(rn f l))->
 derives K(Eq(grade(shape b v)s)(rn f g))->derives K(Eq(flag(shape b v))(rn f h))->
 derives K(Le(Succ(s 2))(rn f t))->derives K(Le(Succ(s 3))(rn f t))->
 data K(shape b v)(pars(ren f p))s->children K Q(ren f p)b v s.
Definition node G Q p b v s (M:derives G(entry(pars p)(s 0)(s 1)(source(shape b v)s)(stamp(shape b v)s)(grade(shape b v)s)(flag(shape b v))))
 (self0:derives G(answers Q p(s 1)(source(shape b v)s)(stamp(shape b v)s)(source(shape b v)s)(stamp(shape b v)s)))
 (D:data G(shape b v)(pars p)s)(C:children G Q p b v s):derives G(good Q p(s 1)(source(shape b v)s)(stamp(shape b v)s)).
Proof.
 pose (k:=shape b v);pose (bound:=fun i=>ArithmeticRankedCompactRows.field G(pars p)(s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k)i M).
 assert (B:derives G(rooms p(s 1)(source k s)(stamp k s))) by (apply and_intro;[exact(bound 1)|apply and_intro;[exact(bound 2)|exact(bound 3)]]).
 destruct C as [kids ask];destruct b,v;
 first[eapply (ArithmeticFusedOccurrenceCopyTreeBuild.node G Q p true true(s 1)(s 2)(s 3)(s 4)(s 5)(s 11)(s 10))|
 eapply (ArithmeticFusedOccurrenceCopyTreeBuild.node G Q p true false(s 1)(s 2)(s 3)(s 4)(s 5)Zero(s 10))|
 eapply (ArithmeticFusedOccurrenceCopyTreeBuild.node G Q p false false(s 1)(s 2)(s 3)(s 4)(s 5)(s 10)Zero)];
 first[exact B|exact(and_left _ _ _ kids)|exact(and_right _ _ _ kids)|idtac].
 all:apply and_intro;[|exact self0].
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;exact (ArithmeticFusedOccurrenceCopyStructural.different G false TLam (ArithmeticTreeCodes.pair_term(s 2)(s 3)) ltac:(discriminate))|apply here].
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;exact (ArithmeticFusedOccurrenceCopyStructural.different G false TPi (ArithmeticTreeCodes.pair_term(s 2)(s 3)) ltac:(discriminate))|apply here].
 - eapply (ArithmeticFusedOccurrenceCopyPrices.write G Q p(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 10)(s 7)(s 8)(s 6)(first_flag(Application true)s)Zero);[exact M|exact (fst D)|exact (snd D)|exact ask].
 - eapply (ArithmeticFusedOccurrenceCopyPrices.write G Q p(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 10)(s 7)(s 8)(s 6)(first_flag(Application false)s)Zero);[exact M|exact (fst D)|exact (snd D)|exact ask].
Defined.
Theorem build G Q p d n t l g h (M:derives G(model_at(pars p)))(O:derives G(row p d n t l g h))
 (self0:derives G(answers Q p n t l t l))(strict:branches G Q p d n t l g h):derives G(good Q p n t l).
Proof.
 eapply (ArithmeticRankedRedexCases.invert G(pars p)d n t l g h);[exact M|eapply and_left;exact O|].
 intros K f mv k s bounds ed en et el eg eh checks data0;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren.
 pose proof (mv _ O) as oo;rewrite ArithmeticUniformStampObservers.row_ren in oo.
 assert (top:derives K(entry(pars(ren f p))(s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k))).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;exact oo];repeat first[split|apply symmetry;assumption|exact tt]. }
 eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[exact en|exact et|exact el|].
 destruct k as [v|v|v].
 - pose (b:=fun i=>ArithmeticRankedCompactRows.field K(pars(ren f p))(s 0)(s 1)(source(Leaf v)s)(stamp(Leaf v)s)(grade(Leaf v)s)(flag(Leaf v))i top).
   destruct v;eapply ArithmeticFusedOccurrenceCopyTreeBuild.leaf;apply and_intro;first[exact(b 1)|apply and_intro;[exact(b 2)|exact(b 3)]].
 - eapply (node K Q(ren f p)true v s);[exact top| |exact data0|].
   + eapply (ArithmeticUniformSweepInduction.move K (self Q)(ren f p) Zero (rn f n)(rn f t)(rn f l)Zero Zero Zero(s 1)(source(Binder v)s)(stamp(Binder v)s)Zero Zero);
     first[apply eq_reflexivity|apply symmetry;assumption|pose proof (mv _ self0) as H;unfold answers in H;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in H;exact H].
   + eapply (strict K f true v s mv ed en et el eg eh);[eapply ArithmeticOrderDeductions.right_equality;[exact et|destruct v;apply first_bound]|eapply ArithmeticOrderDeductions.right_equality;[exact et|destruct v;apply second_bound]|exact data0].
 - eapply (node K Q(ren f p)false v s);[exact top| |exact data0|].
   + eapply (ArithmeticUniformSweepInduction.move K (self Q)(ren f p) Zero (rn f n)(rn f t)(rn f l)Zero Zero Zero(s 1)(source(Application v)s)(stamp(Application v)s)Zero Zero);
     first[apply eq_reflexivity|apply symmetry;assumption|pose proof (mv _ self0) as H;unfold answers in H;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in H;exact H].
   + eapply (strict K f false v s mv ed en et el eg eh);[eapply ArithmeticOrderDeductions.right_equality;[exact et|destruct v;apply first_bound]|eapply ArithmeticOrderDeductions.right_equality;[exact et|destruct v;apply second_bound]|exact data0].
Qed.
End ArithmeticFusedOccurrenceCopyOutput.
Print Assumptions ArithmeticFusedOccurrenceCopyOutput.build.
