(** Finite sets closed under binder children and excluding applications. The bounded induction assertion lowers the grade of actual worker facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram
 ArithmeticRawReplacementCarrier ArithmeticSharedEnvironmentAgreement ArithmeticJointApplicationBounds ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticOffsetContextData ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticLogicalDeductions ArithmeticClauseArguments.
Module ArithmeticBinderSkeletonSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition node X tag a b:=member X (ArithmeticCheckerProgram.binary tag a b).
Definition children X a b:=And (member X a) (member X b).
Definition tests X a b:=And (Imp (node X StructuralCodes.TPi a b) (children X a b))
 (And (Imp (node X StructuralCodes.TLam a b) (children X a b)) (Not (node X StructuralCodes.TApp a b))).
Definition closed V X:=alls 2 V (tests (up 2 X) (Var 1) (Var 0)).
Lemma tests_rename X a b f:rename_formula f (tests X a b)=tests (rename_term f X) (rename_term f a) (rename_term f b).
Proof. unfold tests,node,children,Not;cbn [rename_formula];rewrite !member_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma tests_subst X a b f:subst_formula f (tests X a b)=tests (subst_term f X) (subst_term f a) (subst_term f b).
Proof. unfold tests,node,children,Not;cbn [subst_formula];rewrite !member_subst,!ArithmeticOffsetContextData.binary_subst;reflexivity. Qed.
Lemma closed_rename V X f:rename_formula f (closed V X)=closed (rename_term f V) (rename_term f X).
Proof. unfold closed;rewrite all_block_rename,tests_rename,up_rename;reflexivity. Qed.
Definition check G V X a b (C:derives G (closed V X)) (A:derives G (Le a V)) (B:derives G (Le b V)):derives G (tests X a b).
Proof. pose (s:=fun i=>match i with 0=>b|_=>a end).
 assert (H:forall i,i<2->derives G (Le (s i) V)) by (intros [|i] K;assumption).
 pose proof (assigned 2 G V _ s H C) as D;rewrite tests_subst,assign_up in D;exact D. Defined.
Definition member_eq G X t u (E:derives G (Eq t u)) (M:derives G (member X t)):derives G (member X u).
Proof. pose proof (eq_subst G t u (member (shift_term X) (Var 0))) as F;unfold inst in F;rewrite !member_subst,!instantiate_shift_term in F;exact (F E M). Defined.
Definition point P X t r n E u:=Imp (member X t) (Imp (replaced P r n E t u) (replaced P Zero n E t u)).
Definition at_code P X t:=alls 4 (worker_bound P) (point (up_parameters 4 P) (up 4 X) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P X:=at_code (rename_parameters S P) (shift_term X) (Var 0).
Lemma point_bounded P X t r n E u:bounded (point P X t r n E u).
Proof. unfold point;apply bounded_imp;[apply ArithmeticBoundedDigits.digit_bounded|apply bounded_imp;apply replaced_bounded]. Qed.
Lemma point_rename P X t r n E u f:rename_formula f (point P X t r n E u)=point (rename_parameters f P)
 (rename_term f X) (rename_term f t) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite member_rename,!replaced_rename;reflexivity. Qed.
Lemma point_subst P X t r n E u f:subst_formula f (point P X t r n E u)=point (subst_parameters f P)
 (subst_term f X) (subst_term f t) (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite member_subst,!replaced_subst;reflexivity. Qed.
Lemma at_bounded P X t:bounded (at_code P X t). Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename P X t f:rename_formula f (at_code P X t)=at_code (rename_parameters f P) (rename_term f X) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma at_subst P X t f:subst_formula f (at_code P X t)=at_code (subst_parameters f P) (subst_term f X) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst P X t:inst t (property P X)=at_code P X t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P X f:rename_formula (lift_rename f) (property P X)=property (rename_parameters f P) (rename_term f X).
Proof. unfold property;rewrite at_rename,parameters_shift,rename_shift;reflexivity. Qed.
Lemma past_property P X:past (property P X)=before (property (rename_parameters S P) (shift_term X)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use G P X t r n E u (I:derives G (at_code P X t)) (K:derives G (member X t))
 (H:derives G (replaced P r n E t u)):derives G (replaced P Zero n E t u).
Proof.
 pose (v:=fun i=>match i with 0=>u|1=>E|2=>n|_=>r end).
 assert (B:forall i,i<4->derives G (Le (v i) (worker_bound P))).
 { intros [|[|[|[|i]]]] L;try lia;apply reflects;first [exact (field_bound _ _ _ _ _ 4 H)|exact (field_bound _ _ _ _ _ 2 H)|
 exact (field_bound _ _ _ _ _ 1 H)|exact (field_bound _ _ _ _ _ 0 H)]. }
 pose proof (assigned 4 G (worker_bound P) _ v B I) as D;rewrite point_subst,parameters_assign,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ D K) H).
Defined.
Definition child G P X t a (I:derives G (before (property P X) t)) (B:derives G (Le (Succ a) t)):derives G (at_code P X a).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t a I B) as V;rewrite property_inst in V;exact V. Defined.
Definition cheaper G r n E t u:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Zero;n;E;t;u])
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;t;u])).
Proof. unfold ArithmeticHereditaryProgram.query,invoke;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 cbn [tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive]. Defined.
End ArithmeticBinderSkeletonSyntax.
Print Assumptions ArithmeticBinderSkeletonSyntax.use.
