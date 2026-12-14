(** Finite union of a candidate query set with the literal lambdas and
    zero-budget sources. Membership at an actual occurrence decodes
    its exact triple of depth, term and stamp. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticFormulaActions
 ArithmeticFiniteSets ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticFusedOccurrenceCopyTree ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticSuccessorDeductions
 ArithmeticDevelopedNormalClass ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedQueryFilter.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation inc:=ArithmeticDevelopedNormalClass.included.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation mem:=ArithmeticFiniteComprehension.member.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Definition point V R x n t l:=And(Eq x(code n t l))(inc V R n t l).
Definition source D V R x:=exists_block 3 D(point(up 3 V)(up 3 R)(up 3 x)(Var 2)(Var 1)(Var 0)).
Definition union D V R Z x:=Or(mem Z x)(source D V R x).
Definition predicate D V R Z:=union(shift_term D)(shift_term V)(shift_term R)(shift_term Z)(Var 0).
Definition book D V R Z T:=ArithmeticFiniteSets.realizes(predicate D V R Z)T(Succ(code D D D)).
Lemma point_ren V R x n t l f:rename_formula f(point V R x n t l)=point(rn f V)(rn f R)(rn f x)(rn f n)(rn f t)(rn f l).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticDevelopedNormalClass.inc_ren;reflexivity. Qed.
Lemma point_sub V R x n t l f:subst_formula f(point V R x n t l)=point(st f V)(st f R)(st f x)(st f n)(st f t)(st f l).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyTree.key_sub,ArithmeticDevelopedNormalClass.inc_sub;reflexivity. Qed.
Lemma union_ren D V R Z x f:rename_formula f(union D V R Z x)=union(rn f D)(rn f V)(rn f R)(rn f Z)(rn f x).
Proof. unfold union,source;cbn [rename_formula];rewrite ArithmeticFiniteSetActions.member_rename,block_rename,point_ren,!up_rename;reflexivity. Qed.
Lemma union_sub D V R Z x f:subst_formula f(union D V R Z x)=union(st f D)(st f V)(st f R)(st f Z)(st f x).
Proof. unfold union,source;cbn [subst_formula];rewrite ArithmeticFiniteSetActions.member_subst,block_subst,point_sub,!lifted_up;reflexivity. Qed.
Lemma pred_ren D V R Z f:rename_formula(lift_rename f)(predicate D V R Z)=predicate(rn f D)(rn f V)(rn f R)(rn f Z).
Proof. unfold predicate;rewrite union_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma pred_inst D V R Z x:inst x(predicate D V R Z)=union D V R Z x.
Proof. unfold predicate,inst;rewrite union_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma book_ren D V R Z T f:rename_formula f(book D V R Z T)=book(rn f D)(rn f V)(rn f R)(rn f Z)(rn f T).
Proof. unfold book;rewrite ArithmeticFiniteSetActions.realizes_rename,pred_ren;cbn [rename_term];rewrite ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Theorem fresh G D V R Z:derives G(BEx(cap(Succ(code D D D)))(book(shift_term D)(shift_term V)(shift_term R)(shift_term Z)(Var 0))).
Proof.
 pose proof(ArithmeticFiniteSets.separation G(predicate D V R Z)(Succ(code D D D))ltac:(unfold predicate,union,source;apply bounded_or;[apply ArithmeticBoundedDigits.digit_bounded|apply exists_bounded,bounded_and;[apply bounded_eq|apply ArithmeticDevelopedNormalClass.inc_bounded]]))as found.
 unfold ArithmeticFiniteSets.subset,ArithmeticInductionSyntax.insert in found;rewrite pred_ren in found;change(shift_term(Succ(code D D D)))with(Succ(rn S(code D D D)))in found;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in found;exact found.
Qed.
Definition address G D V R Z T n t l(B:derives G(book D V R Z T))(N:derives G(Le n D))(F:derives G(Le t D))(L:derives G(Le l D)):
 derives G(Iff(mem T(code n t l))(union D V R Z(code n t l))).
Proof.
 pose(bd:=ArithmeticSuccessorDeductions.successor_monotone G _ _ (ArithmeticStructuralCallBounds.pair_monotone G _ _ _ _ N(ArithmeticStructuralCallBounds.pair_monotone G _ _ _ _ F L))).
 pose proof(ArithmeticFiniteSetActions.use_member G(predicate D V R Z)T(Succ(code D D D))(code n t l)B bd)as h;rewrite pred_inst in h;exact h.
Defined.
Definition inherit G D V R Z T n t l(B:derives G(book D V R Z T))(N:derives G(Le n D))(F:derives G(Le t D))(L:derives G(Le l D))(M:derives G(mem Z(code n t l))):derives G(mem T(code n t l)).
Proof. eapply backward;[exact(address G D V R Z T n t l B N F L)|apply or_left;exact M]. Defined.
Definition insert G D V R Z T n t l(B:derives G(book D V R Z T))(N:derives G(Le n D))(F:derives G(Le t D))(L:derives G(Le l D))(H:derives G(inc V R n t l)):derives G(mem T(code n t l)).
Proof.
 eapply backward;[exact(address G D V R Z T n t l B N F L)|apply or_right].
 pose(s:=fun k=>nth k[l;t;n]Zero);eapply(ArithmeticWitnessAssignments.witnesses G 3 D _ s);[intros [|[|[|k]]] z;first[exact L|exact F|exact N|lia]|].
 rewrite point_sub,!assign_up;apply and_intro;[apply eq_reflexivity|exact H].
Defined.
Definition reindex G V R n t l n1 t1 l1(E:derives G(Eq(code n t l)(code n1 t1 l1)))(H:derives G(inc V R n1 t1 l1)):derives G(inc V R n t l).
Proof.
 pose(N:=ArithmeticPairDeductions.first _ _ _ _ _ E);pose(rest:=ArithmeticPairDeductions.second _ _ _ _ _ E).
 pose(F:=ArithmeticPairDeductions.first _ _ _ _ _ rest);pose(L:=ArithmeticPairDeductions.second _ _ _ _ _ rest).
 pose(c0:=eq_subst G n1 n(inc(shift_term V)(shift_term R)(Var 0)(shift_term t1)(shift_term l1))(symmetry _ _ _ N)).
 pose(c1:=eq_subst G t1 t(inc(shift_term V)(shift_term R)(shift_term n)(Var 0)(shift_term l1))(symmetry _ _ _ F)).
 pose(c2:=eq_subst G l1 l(inc(shift_term V)(shift_term R)(shift_term n)(shift_term t)(Var 0))(symmetry _ _ _ L)).
 unfold inst in c0,c1,c2;rewrite !ArithmeticDevelopedNormalClass.inc_sub in c0,c1,c2;cbn [subst_term]in c0,c1,c2;rewrite !instantiate_shift_term in c0,c1,c2;exact(c2(c1(c0 H))).
Defined.
Theorem split G D V R Z T n t l(B:derives G(book D V R Z T))(N:derives G(Le n D))(F:derives G(Le t D))(L:derives G(Le l D))(M:derives G(mem T(code n t l))):
 derives G(Or(mem Z(code n t l))(inc V R n t l)).
Proof.
 eapply or_elim;[exact(forward _ _ _ (address G D V R Z T n t l B N F L) M)|apply or_left,here|apply or_right].
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3);[|apply here];unfold raise;rewrite ArithmeticDevelopedNormalClass.inc_ren.
 match goal with |-derives (?A::_) _=>pose(h:=here (context 3 D (source D V R(code n t l)::G)) A)end.
 eapply(reindex _ _ _ _ _ _ (Var 2)(Var 1)(Var 0));[|exact(and_right _ _ _ h)].
 pose proof(and_left _ _ _ h)as e;unfold up in e;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in e;exact e.
Qed.
End ArithmeticDevelopedQueryFilter.
Print Assumptions ArithmeticDevelopedQueryFilter.fresh.
