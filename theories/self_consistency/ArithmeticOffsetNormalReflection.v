(** Normality reflected through an actual offset, at any scoped source.
    The recovered normal-query budget depends on the source scope carrier,
    not on the model in which the offset value was observed to be normal. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticFactTransport
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticNormalConstructors ArithmeticNormalViews ArithmeticNormalInversion
 ArithmeticNormalAtomicView ArithmeticScopeViews ArithmeticScopeModelRecovery ArithmeticRawNormalRecoverySyntax
 ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView ArithmeticDigitBounds ArithmeticAdditionCancellation.
Module ArithmeticOffsetNormalReflection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax.
Import ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
(** Scope carrier/table, recovered-normal carrier/table, offset carrier/table,
    observed-normal carrier/table, and the two external relation interfaces. *)
Definition ren f (p:nat->term):=fun i=>rename_term f (p i).
Definition sub f (p:nat->term):=fun i=>subst_term f (p i).
Definition lift j:=ren (fun i=>j+i).
Lemma ren_lift j f t:rename_term (ArithmeticClauseRenaming.lift_many j f) (rename_term (fun i=>j+i) t)=
 rename_term (fun i=>j+i) (rename_term f t).
Proof. apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma sub_lift j f t:subst_term (ArithmeticGroundHornSyntax.lifts j f) (rename_term (fun i=>j+i) t)=
 rename_term (fun i=>j+i) (subst_term f t).
Proof. apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma assign_lift j a t:subst_term (ArithmeticLocalAssignments.assign j a) (rename_term (fun i=>j+i) t)=t.
Proof. apply ArithmeticLocalAssignments.assign_up. Qed.
Local Abbreviation nf q B T n t:=(fact T (Succ B) (ArithmeticNormalizedProgram.slot (normal_op q)) [n;t]).
Local Abbreviation scope p n t:=(fact (p 1) (Succ (p 0)) Scope [n;t]).
Local Abbreviation offset p k d t u:=(fact (p 5) (Succ (p 4)) Shift [k;d;t;u]).
Definition models (p:nat->term):=And (model (p 0) (p 1) (Succ (p 0)))
 (And (ArithmeticNormalizedFacts.model (p 2) (p 1) (Succ (p 0)) (p 3) (Succ (p 2)))
 (And (ArithmeticOffsetShiftProgram.model (p 4) (p 8) (p 9) (p 5) (Succ (p 4)))
 (And (ArithmeticNormalizedFacts.model (p 6) (p 10) (p 11) (p 7) (Succ (p 6)))
 (Le (ArithmeticRawNormalRecoverySyntax.limit (p 0)) (p 2))))).
Definition width (p:nat->term):=Add (p 0) (Add (p 4) (p 6)).
Definition point p q t n k d u l:=Imp (scope p n t) (Imp (offset p k d t u)
 (Imp (nf q (p 6) (p 7) l u) (nf q (p 2) (p 3) n t))).
Definition row p q t:=alls 5 (width p)
 (point (lift 5 p) q (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition joint p t:=And (row p true t) (row p false t).
Definition property p:=joint (ren Datatypes.S p) (Var 0).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Lemma models_ren p f:rename_formula f (models p)=models (ren f p).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,!ArithmeticNormalizedFacts.model_rename,
 ArithmeticOffsetShiftProgram.model_rename,ArithmeticRawNormalRecoverySyntax.limit_rename;reflexivity. Qed.
Lemma point_ren p q t n k d u l f:rename_formula f (point p q t n k d u l)=
 point (ren f p) q (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f d) (rename_term f u) (rename_term f l).
Proof. unfold point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_sub p q t n k d u l f:subst_formula f (point p q t n k d u l)=
 point (sub f p) q (subst_term f t) (subst_term f n) (subst_term f k) (subst_term f d) (subst_term f u) (subst_term f l).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma row_ren p q t f:rename_formula f (row p q t)=row (ren f p) q (rename_term f t).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren.
 unfold point,lift,ren,width;cbn beta;rewrite !ArithmeticBoundedClauseSyntax.up_rename,!ren_lift;reflexivity. Qed.
Lemma row_sub p q t f:subst_formula f (row p q t)=row (sub f p) q (subst_term f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub.
 unfold point,lift,sub,ren,width;cbn beta;rewrite !ArithmeticGroundHornSyntax.lifted_up,!sub_lift;reflexivity. Qed.
Lemma joint_ren p t f:rename_formula f (joint p t)=joint (ren f p) (rename_term f t).
Proof. unfold joint;cbn [rename_formula];rewrite !row_ren;reflexivity. Qed.
Lemma joint_sub p t f:subst_formula f (joint p t)=joint (sub f p) (subst_term f t).
Proof. unfold joint;cbn [subst_formula];rewrite !row_sub;reflexivity. Qed.
Lemma property_inst p t:inst t (property p)=joint p t.
Proof. unfold property,inst;rewrite joint_sub.
 unfold joint,row,point,lift,sub,ren,width;cbn beta;rewrite !instantiate_shift_term;reflexivity. Qed.
Lemma property_ren p f:rename_formula (lift_rename f) (property p)=property (ren f p).
Proof. unfold property;rewrite joint_ren.
 unfold joint,row,point,lift,sub,ren,width;cbn beta;rewrite !rename_shift;reflexivity. Qed.
Lemma past_property p:past (property p)=before (property (ren Datatypes.S p)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_ren;reflexivity. Qed.
Lemma joint_bounded p t:bounded (joint p t).
Proof. unfold joint,row,point;apply bounded_and;apply alls_bounded;repeat apply bounded_imp;apply fact_bounded. Qed.
Definition use_row G p q t n k d u l (H:derives G (row p q t))
 (S:derives G (scope p n t)) (O:derives G (offset p k d t u)) (N:derives G (nf q (p 6) (p 7) l u)):
 derives G (nf q (p 2) (p 3) n t).
Proof.
 pose (a:=fun i=>match i with 0=>l|1=>u|2=>d|3=>k|_=>n end).
 assert (fits:forall i,i<5->derives G (Le (a i) (width p))).
 { intros [|[|[|[|[|i]]]]] hi;try lia;cbn [a];unfold width.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [l;u] 0 N)|].
     eapply transitive;apply ArithmeticDigitBounds.extend_left.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Shift [k;d;t;u] 3 O)|].
     eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Shift [k;d;t;u] 1 O)|].
     eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Shift [k;d;t;u] 0 O)|].
     eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Scope [n;t] 0 S)|].
     apply ArithmeticAdditionCancellation.extend_right. }
 pose proof (ArithmeticUniversalBlocks.assigned 5 G _ _ a fits H) as r.
 rewrite point_sub in r;unfold point,sub,lift,ren in r;cbn beta in r;
 rewrite !ArithmeticLocalAssignments.assign_up,!assign_lift in r;cbn [subst_term ArithmeticLocalAssignments.assign a] in r.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ r S) O) N).
Defined.
Definition earlier G p q root t n k d u l (H:derives G (before (property p) root))
 (lt:derives G (Le (Succ t) root)) (S:derives G (scope p n t))
 (O:derives G (offset p k d t u)) (N:derives G (nf q (p 6) (p 7) l u)):
 derives G (nf q (p 2) (p 3) n t).
Proof.
 pose proof (ArithmeticPrefixRules.use_row _ _ _ _ H lt) as r;rewrite property_inst in r.
 eapply use_row;[destruct q;[exact (and_left _ _ _ r)|exact (and_right _ _ _ r)]|exact S|exact O|exact N].
Defined.
Definition head_bound G p q n t (M:derives G (models p)) (S:derives G (scope p n t)):
 derives G (Le (ArithmeticNormalizedProgram.query (normal_op q) [n;t]) (p 2)).
Proof. eapply ArithmeticRawNormalRecoverySyntax.head_bound;[field M|apply ArithmeticDiscreteOrder.reflects;exact (and_left _ _ _ S)]. Defined.
Definition node G p c root n k d a b x y l (M:derives G (models p))
 (H:derives G (before (property p) root)) (ltA:derives G (Le (Succ a) root)) (ltB:derives G (Le (Succ b) root))
 (S:derives G (scope p n (binary (tag c) a b)))
 (OA:derives G (offset p k d a x)) (OB:derives G (offset p (next c k) d b y))
 (N:derives G (nf (normal c) (p 6) (p 7) l (binary (tag c) x y))):
 derives G (nf (normal c) (p 2) (p 3) n (binary (tag c) a b)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G c _ _ n a b (and_left _ _ _ M) S) as sc.
 pose proof (ArithmeticNormalViews.node_children G c (p 6) (p 10) (p 11) (p 7) (Succ (p 6)) l x y ltac:(field M) N) as nc.
 eapply ArithmeticNormalConstructors.node;[field M| | |exact (head_bound _ _ _ _ _ M S)].
 - eapply (earlier _ p (first_normal c));[exact H|exact ltA|exact (and_left _ _ _ sc)|exact OA|exact (and_left _ _ _ nc)].
 - eapply (earlier _ p true);[exact H|exact ltB|exact (and_right _ _ _ sc)|exact OB|exact (and_right _ _ _ nc)].
Defined.
Definition node_for G p q c root n k d a b x y l (M:derives G (models p))
 (H:derives G (before (property p) root)) (ltA:derives G (Le (Succ a) root)) (ltB:derives G (Le (Succ b) root))
 (S:derives G (scope p n (binary (tag c) a b)))
 (OA:derives G (offset p k d a x)) (OB:derives G (offset p (next c k) d b y))
 (N:derives G (nf q (p 6) (p 7) l (binary (tag c) x y))):
 derives G (nf q (p 2) (p 3) n (binary (tag c) a b)).
Proof.
 assert (make:derives G (nf (normal c) (p 6) (p 7) l (binary (tag c) x y))->
  derives G (nf (normal c) (p 2) (p 3) n (binary (tag c) a b))) by
  (intro h;exact (node G p c root n k d a b x y l M H ltA ltB S OA OB h)).
 destruct q,c;cbn [normal tag] in *.
 - eapply ArithmeticNormalConstructors.atomic;[field M|apply make|exact (head_bound _ _ true _ _ M S)].
   eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|field M|exact N].
 - exact (make N).
 - eapply ArithmeticNormalConstructors.atomic;[field M|apply make|exact (head_bound _ _ true _ _ M S)].
   eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|field M|exact N].
 - exact (make N).
 - apply false_elim;eapply (ArithmeticNormalInversion.atomic_no_lambda _ (p 6) (p 10) (p 11) (p 7) (Succ (p 6)));[field M|exact N].
 - exact (make N).
Defined.
Definition node_branch G p q c n k d t u l (M:derives G (models p))
 (H:derives G (before (property p) t)) (S:derives G (scope p n t)) (N:derives G (nf q (p 6) (p 7) l u)):
 branch (ArithmeticOffsetShiftProgram.node_rule c) G (p 4) (p 8) (p 9) (p 5) (Succ (p 4))
 (invoke Shift [k;d;t;u]) (nf q (p 2) (p 3) n t).
Proof.
 pose proof (push 6 (p 4) G _ M) as mm;unfold raise in mm;rewrite models_ren in mm.
 pose proof (push 6 (p 4) G _ H) as hh;unfold raise in hh;rewrite before_rename,property_ren in hh.
 pose proof (push 6 (p 4) G _ S) as ss;unfold raise in ss;rewrite fact_rename in ss;cbn [map] in ss.
 pose proof (push 6 (p 4) G _ N) as nn;unfold raise in nn;rewrite fact_rename in nn;cbn [map] in nn.
 unfold branch;rewrite ArithmeticOffsetShiftNodeView.node_size;unfold raise;rewrite fact_rename;cbn [map].
 match goal with |-derives ?J _=>
 pose proof (argument J (ArithmeticOffsetShiftProgram.node_rule c) (p 8) (p 9) (p 5) (Succ (p 4)) Shift
  [Var 0;Var 1;binary (tag c) (Var 2) (Var 3);binary (tag c) (Var 4) (Var 5)] [k;d;t;u]
  2 eq_refl (here _ _)) as et;
 pose proof (argument J (ArithmeticOffsetShiftProgram.node_rule c) (p 8) (p 9) (p 5) (Succ (p 4)) Shift
  [Var 0;Var 1;binary (tag c) (Var 2) (Var 3);binary (tag c) (Var 4) (Var 5)] [k;d;t;u]
  3 eq_refl (here _ _)) as eu;
 pose proof (recursive_premise J (ArithmeticOffsetShiftProgram.node_rule c) (p 8) (p 9) (p 5) (Succ (p 4))
  (invoke Shift [k;d;t;u]) 0 Shift [Var 0;Var 1;Var 2;Var 4] ltac:(destruct c;cbn;lia) eq_refl (here _ _)) as oa;
 pose proof (recursive_premise J (ArithmeticOffsetShiftProgram.node_rule c) (p 8) (p 9) (p 5) (Succ (p 4))
  (invoke Shift [k;d;t;u]) 1 Shift [next c (Var 0);Var 1;Var 3;Var 5] ltac:(destruct c;cbn;lia) eq_refl (here _ _)) as ob
 end.
 rewrite ArithmeticOffsetShiftNodeView.node_size in et,eu,oa,ob.
 eapply (ArithmeticFactTransport.transport _ _ _ _ [up 6 n;binary (tag c) (Var 2) (Var 3)]);
 [split;[apply eq_reflexivity|split;[exact et|exact tt]]|].
 eapply (node_for _ (lift 6 p) q c (up 6 t) (up 6 n) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (up 6 l));
 [apply under;exact mm|apply under;exact hh|eapply right_equality;[exact et|apply first_bound]|
 eapply right_equality;[exact et|apply second_bound]| |exact oa|exact ob|].
 - eapply ArithmeticFactTransport.transport;[|apply under;exact ss];split;[apply eq_reflexivity|split;[apply symmetry;exact et|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|apply under;exact nn];split;[apply eq_reflexivity|split;[apply symmetry;exact eu|exact tt]].
Defined.
Definition leaf G p q variable n a (M:derives G (models p))
 (S:derives G (scope p n (unary (ArithmeticNormalConstructors.leaf_tag variable) a))):
 derives G (nf q (p 2) (p 3) n (unary (ArithmeticNormalConstructors.leaf_tag variable) a)).
Proof.
 assert (base:derives G (nf false (p 2) (p 3) n (unary (ArithmeticNormalConstructors.leaf_tag variable) a))) by
  (eapply ArithmeticNormalConstructors.leaf;[field M|exact S|exact (head_bound _ _ false _ _ M S)]).
 destruct q;[eapply ArithmeticNormalConstructors.atomic;[field M|exact base|exact (head_bound _ _ true _ _ M S)]|exact base].
Defined.
Inductive leaf_case:=SortLeaf|BelowLeaf|AboveLeaf.
Definition leaf_rule c:=match c with SortLeaf=>ArithmeticOffsetShiftProgram.sort_rule|
 BelowLeaf=>ArithmeticOffsetShiftProgram.below_rule|AboveLeaf=>ArithmeticOffsetShiftProgram.above_rule end.
Definition variable c:=match c with SortLeaf=>false|_=>true end.
Definition leaf_count c:=match c with AboveLeaf=>5|_=>4 end.
Definition leaf_output c:=unary (ArithmeticNormalConstructors.leaf_tag (variable c)) (Var (match c with AboveLeaf=>4|_=>2 end)).
Lemma leaf_size c:local_count (body (leaf_rule c))=leaf_count c.
Proof. destruct c;reflexivity. Qed.
Definition leaf_branch G p q c n k d t u (M:derives G (models p)) (S:derives G (scope p n t)):
 branch (leaf_rule c) G (p 4) (p 8) (p 9) (p 5) (Succ (p 4))
 (invoke Shift [k;d;t;u]) (nf q (p 2) (p 3) n t).
Proof.
 pose proof (push (leaf_count c) (p 4) G _ M) as mm;unfold raise in mm;rewrite models_ren in mm.
 pose proof (push (leaf_count c) (p 4) G _ S) as ss;unfold raise in ss;rewrite fact_rename in ss;cbn [map] in ss.
 unfold branch;rewrite leaf_size;unfold raise;rewrite fact_rename;cbn [map].
 match goal with |-derives ?J _=>
 pose proof (argument J (leaf_rule c) (p 8) (p 9) (p 5) (Succ (p 4)) Shift
  [Var 0;Var 1;unary (ArithmeticNormalConstructors.leaf_tag (variable c)) (Var 2);leaf_output c] [k;d;t;u]
  2 ltac:(destruct c;reflexivity) (here _ _)) as et end.
 rewrite leaf_size in et.
 eapply (ArithmeticFactTransport.transport _ _ _ _ [up (leaf_count c) n;unary (ArithmeticNormalConstructors.leaf_tag (variable c)) (Var 2)]);
 [split;[apply eq_reflexivity|split;[exact et|exact tt]]|].
 eapply (leaf _ (lift (leaf_count c) p) q (variable c));[apply under;exact mm|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact ss];split;[apply eq_reflexivity|split;[apply symmetry;exact et|exact tt]].
Defined.
Definition step G p q t n k d u l (M:derives G (models p))
 (H:derives G (before (property p) t)) (S:derives G (scope p n t))
 (O:derives G (offset p k d t u)) (N:derives G (nf q (p 6) (p 7) l u)):
 derives G (nf q (p 2) (p 3) n t).
Proof.
 eapply (ArithmeticOffsetShiftProgram.cases G (p 4) (p 8) (p 9) (p 5) (Succ (p 4)) k d t u);
 [|field M|exact O].
 split;[exact (leaf_branch G p q SortLeaf n k d t u M S)|].
 split;[exact (leaf_branch G p q BelowLeaf n k d t u M S)|].
 split;[exact (leaf_branch G p q AboveLeaf n k d t u M S)|].
 split;[exact (node_branch G p q PiNode n k d t u l M H S N)|].
 split;[exact (node_branch G p q LamNode n k d t u l M H S N)|].
 split;[exact (node_branch G p q AppNode n k d t u l M H S N)|exact tt].
Defined.
Definition row_step G p q t (M:derives G (models p)) (H:derives G (before (property p) t)):
 derives G (row p q t).
Proof.
 pose proof (push 5 (width p) G _ M) as mm;unfold raise in mm;rewrite models_ren in mm.
 pose proof (push 5 (width p) G _ H) as hh;unfold raise in hh;rewrite before_rename,property_ren in hh.
 apply introduce;do 3 apply imp_intro.
 eapply (step _ (lift 5 p) q (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [do 3 apply under;exact mm|do 3 apply under;exact hh|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Theorem all_reflected G p (M:derives G (models p)):derives G (All (property p)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply joint_bounded|].
 pose proof (renaming _ _ Datatypes.S M) as mm;rewrite models_ren in mm.
 apply all_intro,imp_intro.
 match goal with |-derives ?J _=>assert (hh:derives J (before (property (ren Datatypes.S p)) (Var 0))) by
 (refine (eq_rect _ (fun X=>derives J X) _ _ (past_property p));apply here) end.
 apply and_intro;eapply row_step;[apply under;exact mm|exact hh|apply under;exact mm|exact hh].
Qed.
Theorem reflect G p q t n k d u l (M:derives G (models p))
 (S:derives G (scope p n t)) (O:derives G (offset p k d t u)) (N:derives G (nf q (p 6) (p 7) l u)):
 derives G (nf q (p 2) (p 3) n t).
Proof.
 pose proof (all_elim G _ t (all_reflected G p M)) as h;rewrite property_inst in h.
 eapply use_row;[destruct q;[exact (and_left _ _ _ h)|exact (and_right _ _ _ h)]|exact S|exact O|exact N].
Qed.
End ArithmeticOffsetNormalReflection.
Print Assumptions ArithmeticOffsetNormalReflection.all_reflected.
Print Assumptions ArithmeticOffsetNormalReflection.reflect.
