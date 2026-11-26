(** Bounded Separation on encoded physical triples, for an arbitrary
    arithmetic occurrence predicate. At the actual depth, term and
    stamp, table membership is equivalent to that same predicate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticDiscreteOrder ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticFiniteSets ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepInduction ArithmeticUniformSweepActions ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTreeLive ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineImage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation cap:=ArithmeticFusedOccurrenceCopyTreeLive.cap. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition point A p i j x n t l:=And(Eq x(code n t l))(test A p Zero n t l i j).
Definition source A p i j x:=exists_block 3(rank p)(point A(ren(fun z=>3+z)p)(up 3 i)(up 3 j)(up 3 x)(Var 2)(Var 1)(Var 0)).
Definition pred A p i j:=source A(ren S p)(shift_term i)(shift_term j)(Var 0).
Definition book A p i j T:=ArithmeticFiniteSets.realizes(pred A p i j)T(Succ(code(rank p)(rank p)(rank p))).
Lemma point_ext A p q i j x n t l(E:forall k,p k=q k):point A p i j x n t l=point A q i j x n t l.
Proof. unfold point;rewrite(ArithmeticRankedOccurrenceInduction.test_ext A p q _ _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren A p i j x n t l f:rename_formula f(point A p i j x n t l)=point A(ren f p)(rn f i)(rn f j)(rn f x)(rn f n)(rn f t)(rn f l).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity. Qed.
Lemma point_sub A p i j x n t l f:subst_formula f(point A p i j x n t l)=point A(sub f p)(st f i)(st f j)(st f x)(st f n)(st f t)(st f l).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Lemma src_ext A p q i j x(E:forall k,p k=q k):source A p i j x=source A q i j x.
Proof. unfold source;assert(v:rank p=rank q)by(unfold rank;repeat rewrite E;reflexivity);rewrite v;f_equal;apply point_ext;intro k;unfold ren;rewrite E;reflexivity. Qed.
Lemma src_ren A p i j x f:rename_formula f(source A p i j x)=source A(ren f p)(rn f i)(rn f j)(rn f x).
Proof. unfold source;rewrite block_rename,point_ren,!up_rename,ArithmeticUniformStampObservers.rank_ren;f_equal;apply point_ext;intro k;apply up_rename. Qed.
Lemma src_sub A p i j x f:subst_formula f(source A p i j x)=source A(sub f p)(st f i)(st f j)(st f x).
Proof. unfold source;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,!lifted_up,ArithmeticUniformSweepActions.rank_sub;f_equal;apply point_ext;intro k;apply lifted_up. Qed.
Lemma pred_ren A p i j f:rename_formula(lift_rename f)(pred A p i j)=pred A(ren f p)(rn f i)(rn f j).
Proof. unfold pred;rewrite src_ren,!ArithmeticFormulaActions.rename_shift;apply src_ext;intro h;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma pred_inst A p i j x:inst x(pred A p i j)=source A p i j x.
Proof. unfold pred,inst;rewrite src_sub,!instantiate_shift_term;apply src_ext;intro h;apply instantiate_shift_term. Qed.
Lemma book_ren A p i j T f:rename_formula f(book A p i j T)=book A(ren f p)(rn f i)(rn f j)(rn f T).
Proof. unfold book;rewrite ArithmeticFiniteSetActions.realizes_rename,pred_ren;cbn [rename_term];rewrite ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Theorem make G A p i j:derives G(BEx(cap p)(book A(ren S p)(shift_term i)(shift_term j)(Var 0))).
Proof.
 pose proof(ArithmeticFiniteSets.separation G(pred A p i j)(Succ(code(rank p)(rank p)(rank p)))ltac:(apply exists_bounded,bounded_and;[apply bounded_eq|apply ArithmeticRankedOccurrenceInduction.test_bounded]))as H.
 unfold ArithmeticFiniteSets.subset,ArithmeticInductionSyntax.insert in H;rewrite pred_ren in H;change(shift_term(Succ(code(rank p)(rank p)(rank p))))with(Succ(rn S(code(rank p)(rank p)(rank p))))in H;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticUniformStampObservers.rank_ren in H;exact H.
Qed.
Definition fresh G A p i j X(go:forall K f T,ext G K f->derives K(Le T(cap(ren f p)))->derives K(book A(ren f p)(rn f i)(rn f j)T)->derives K(rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact(make G A p i j)|];eapply(go _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|rewrite <-ArithmeticFusedOccurrenceCopyTreeLive.cap_ren;eapply and_left;apply here|eapply and_right;apply here]. Defined.
Definition lookup G A p i j T n t l(B:derives G(book A p i j T))(N:derives G(Le n(rank p)))(F:derives G(Le t(rank p)))(L:derives G(Le l(rank p))):
 derives G(Iff(mem T(code n t l))(source A p i j(code n t l))).
Proof. pose(bd:=ArithmeticSuccessorDeductions.successor_monotone G _ _ (ArithmeticStructuralCallBounds.pair_monotone G _ _ _ _ N(ArithmeticStructuralCallBounds.pair_monotone G _ _ _ _ F L))).
 pose proof(ArithmeticFiniteSetActions.use_member G(pred A p i j)T(Succ(code(rank p)(rank p)(rank p)))(code n t l)B bd)as e;rewrite pred_inst in e;exact e. Defined.
Theorem insert G A p i j T n t l(B:derives G(book A p i j T))(N:derives G(Le n(rank p)))(F:derives G(Le t(rank p)))(L:derives G(Le l(rank p)))(H:derives G(test A p Zero n t l i j)):derives G(mem T(code n t l)).
Proof.
 eapply backward;[exact(lookup G A p i j T n t l B N F L)|].
 pose(s:=fun k=>nth k[l;t;n]Zero);eapply(ArithmeticWitnessAssignments.witnesses G 3(rank p)_ s);[intros [|[|[|k]]] b;first[exact N|exact F|exact L|lia]|].
 rewrite point_sub,!assign_up,(point_ext A _ p _ _ _ _ _ _ (fun h=>assign_up 3 s(p h)));apply and_intro;[apply eq_reflexivity|exact H].
Qed.
Theorem read G A p i j T n t l(B:derives G(book A p i j T))(N:derives G(Le n(rank p)))(F:derives G(Le t(rank p)))(L:derives G(Le l(rank p)))(H:derives G(mem T(code n t l))):derives G(test A p Zero n t l i j).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3(rank p));[|exact(forward _ _ _ (lookup G A p i j T n t l B N F L) H)].
 unfold raise;rewrite ArithmeticRankedOccurrenceInduction.test_rename;match goal with |-derives(?V::?J) _=>pose(v:=here J V)end.
 pose proof(and_left _ _ _ v)as e;unfold up in e;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in e.
 pose(en:=ArithmeticPairDeductions.first _ _ _ _ _ e);pose(pair:=ArithmeticPairDeductions.second _ _ _ _ _ e).
 pose(et:=ArithmeticPairDeductions.first _ _ _ _ _ pair);pose(el:=ArithmeticPairDeductions.second _ _ _ _ _ pair).
 eapply ArithmeticUniformSweepInduction.move;[apply eq_reflexivity|apply symmetry;exact en|apply symmetry;exact et|apply symmetry;exact el|apply eq_reflexivity|apply eq_reflexivity|eapply and_right;exact v].
Qed.
End ArithmeticFusedOccurrenceCopySpineImage.
Print Assumptions ArithmeticFusedOccurrenceCopySpineImage.make.
Print Assumptions ArithmeticFusedOccurrenceCopySpineImage.read.
