(** Bounded decompositions used to compare two passes, including one whose
    Normal shortcut omits everything below the current node. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticDigitSubstitution
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticGroundHornSyntax ArithmeticContextInsertionSyntax ArithmeticTypedEnvironmentSyntax ArithmeticParallelPassObservation ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticParallelPassViewSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Definition radius (p:nat->term):=Add (p 0) (p 4).
Definition plain_field G p a n t j (H:derives G (plain p a n t)):derives G (Le (nth j [n;t] Zero) (radius p)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (p 3) (Succ (p 4)) _ [n;t] j H)|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition fixed_field G p n t j (H:derives G (fixed p n t)):derives G (Le (nth j [n;t] Zero) (radius p)).
Proof. eapply or_elim;[exact H|eapply (plain_field _ p false n t j);apply here|eapply (plain_field _ p true n t j);apply here]. Defined.
Definition field G p n t u j (H:derives G (obs p n t u)):derives G (Le (nth j [n;t;u] Zero) (radius p)).
Proof.
 eapply or_elim;[exact H| |eapply transitive;[apply reflects;exact (field_bound _ (p 5) (Succ (p 0)) Context [n;t;u] j (here _ _))|apply ArithmeticAdditionCancellation.extend_right]].
 destruct j as [|[|[|j]]];[eapply (fixed_field _ p n t 0);eapply and_left;apply here|eapply (fixed_field _ p n t 1);eapply and_left;apply here|
 eapply left_equality;[eapply and_right;apply here|eapply (fixed_field _ p n t 1);eapply and_left;apply here]|
 destruct j;apply zero].
Defined.
Definition contracted (p:nat->term) body U v:=fact (p 1) (Succ (p 2)) Substitute [Zero;U;body;v].
Definition beta_body p F U v a b:=And (Eq F (binary TLam a b)) (contracted p b U v).
Definition beta p F U v:=exists_block 2 (radius p) (beta_body (ren (fun i=>2+i) p) (up 2 F) (up 2 U) (up 2 v) (Var 1) (Var 0)).
Definition effect p F U v:=Or (And (Not (ArithmeticTypedEnvironmentSyntax.lambda F)) (Eq v (binary TApp F U))) (beta p F U v).
Definition details p q n a b v x y:=And (obs p n a x) (And (obs p (next q n) b y)
 (match q with AppNode=>effect p x y v|_=>Eq v (binary (tag q) x y) end)).
Definition view p q n a b v:=exists_block 2 (radius p) (details (ren (fun i=>2+i) p) q (up 2 n) (up 2 a) (up 2 b) (up 2 v) (Var 1) (Var 0)).
Lemma contracted_rename p b u v g:rename_formula g (contracted p b u v)=contracted (ren g p) (rename_term g b) (rename_term g u) (rename_term g v).
Proof. unfold contracted;rewrite fact_rename;reflexivity. Qed.
Lemma beta_body_rename p F U v a b g:rename_formula g (beta_body p F U v a b)=beta_body (ren g p) (rename_term g F) (rename_term g U) (rename_term g v) (rename_term g a) (rename_term g b).
Proof. unfold beta_body;cbn [rename_formula];rewrite contracted_rename,binary_rename;reflexivity. Qed.
Lemma beta_body_subst p F U v a b g:subst_formula g (beta_body p F U v a b)=beta_body (sub g p) (subst_term g F) (subst_term g U) (subst_term g v) (subst_term g a) (subst_term g b).
Proof. unfold beta_body,contracted;cbn [subst_formula];rewrite fact_subst,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma beta_rename p F U v g:rename_formula g (beta p F U v)=beta (ren g p) (rename_term g F) (rename_term g U) (rename_term g v).
Proof. unfold beta;rewrite ArithmeticBoundedClauseSyntax.block_rename,beta_body_rename,!ArithmeticBoundedClauseSyntax.up_rename.
 unfold ren,radius,up;cbn [rename_term ArithmeticClauseRenaming.lift_many lift_rename];f_equal.
 unfold beta_body,contracted;cbn [rename_formula];rewrite !rename_term_comp;reflexivity. Qed.
Lemma beta_subst p F U v g:subst_formula g (beta p F U v)=beta (sub g p) (subst_term g F) (subst_term g U) (subst_term g v).
Proof. unfold beta;rewrite ArithmeticGroundHornSyntax.block_subst,beta_body_subst,!ArithmeticGroundHornSyntax.lifted_up.
 unfold beta_body,contracted,sub,ren,radius;cbn [subst_term].
 fold (up 2 (p 1)) (up 2 (p 2));rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma effect_rename p F U v g:rename_formula g (effect p F U v)=effect (ren g p) (rename_term g F) (rename_term g U) (rename_term g v).
Proof. unfold effect,Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,binary_rename,beta_rename;reflexivity. Qed.
Lemma effect_subst p F U v g:subst_formula g (effect p F U v)=effect (sub g p) (subst_term g F) (subst_term g U) (subst_term g v).
Proof. unfold effect,Not;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_subst,ArithmeticContextInsertionSyntax.binary_subst,beta_subst;reflexivity. Qed.
Lemma details_rename p q n a b v x y g:rename_formula g (details p q n a b v x y)=details (ren g p) q (rename_term g n) (rename_term g a) (rename_term g b) (rename_term g v) (rename_term g x) (rename_term g y).
Proof. unfold details;cbn [rename_formula];destruct q;rewrite !obs_rename,?effect_rename,?binary_rename;reflexivity. Qed.
Lemma details_subst p q n a b v x y g:subst_formula g (details p q n a b v x y)=details (sub g p) q (subst_term g n) (subst_term g a) (subst_term g b) (subst_term g v) (subst_term g x) (subst_term g y).
Proof. unfold details;cbn [subst_formula];destruct q;rewrite !obs_subst,?effect_subst,?ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma details_ext p p' q n a b v x y (E:forall i,p i=p' i):details p q n a b v x y=details p' q n a b v x y.
Proof. unfold details,obs,same,fixed,plain,actual,effect,beta,beta_body,contracted,radius,ren;
 destruct q;rewrite ?(E 0),?(E 1),?(E 2),?(E 3),?(E 4),?(E 5);reflexivity. Qed.
Lemma view_rename p q n a b v g:rename_formula g (view p q n a b v)=view (ren g p) q (rename_term g n) (rename_term g a) (rename_term g b) (rename_term g v).
Proof. unfold view;rewrite ArithmeticBoundedClauseSyntax.block_rename,details_rename,!ArithmeticBoundedClauseSyntax.up_rename;f_equal.
 apply details_ext;intro i;unfold ren;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Definition intro_view G p q n a b v x y (H:derives G (details p q n a b v x y)):derives G (view p q n a b v).
Proof.
 unfold view;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>y|_=>x end)).
 - intros [|[|i]] B;try lia;[exact (field G p (next q n) b y 2 (and_left _ _ _ (and_right _ _ _ H)))|exact (field G p n a x 2 (and_left _ _ _ H))].
 - rewrite details_subst,!ArithmeticLocalAssignments.assign_up.
   eapply eq_rect;[exact H|];apply details_ext;intro z;unfold sub,ren;symmetry;apply ArithmeticLocalAssignments.assign_up.
Defined.
Definition intro_beta G p n f F U v a b (O:derives G (obs p n f F)) (E:derives G (Eq F (binary TLam a b))) (S0:derives G (contracted p b U v)):derives G (beta p F U v).
Proof.
 unfold beta;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>b|_=>a end)).
 - pose proof (field G p n f F 2 O) as H;cbn [nth] in H.
   pose proof (left_equality G F (binary TLam a b) (radius p) E H) as D.
   intros [|[|i]] B;try lia;[eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact D]|
    eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact D]].
 - rewrite beta_body_subst,!ArithmeticLocalAssignments.assign_up;unfold beta_body,contracted,sub,ren;fold (up 2 (p 1)) (up 2 (p 2));
   rewrite !ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Defined.
End ArithmeticParallelPassViewSyntax.
Print Assumptions ArithmeticParallelPassViewSyntax.intro_view.
