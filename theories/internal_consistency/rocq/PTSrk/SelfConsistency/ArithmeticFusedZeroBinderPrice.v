(** Fixed tower cost of the entire rank-zero replay reserve, including every
    binder depth. Bound the nested templates separately to avoid expanding
    the raw-totality capacity under iteration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticUniformRawReplacement ArithmeticIteratedEnvironmentBounds
 ArithmeticRawReplacementTotalBounds ArithmeticRawSubstitutionBounds ArithmeticEnvironmentLookupShiftConstruction
 ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroReentry ArithmeticRawNormalRecoverySyntax ArithmeticJointApplicationBounds
 ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTowerFixedIteration.
Module ArithmeticFusedZeroBinderPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Definition pack x y:=Add (ArithmeticEnvironmentLookupShiftConstruction.limit y)
 (Add x (Add y (ArithmeticRawReplacementTotalBounds.limit x y))).
Definition post s a:=Add s (Add (ArithmeticJointApplicationBounds.limit s)
 (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Scope [a;s]))).
Lemma pack_subst x y f : subst_term f (pack x y)=pack (subst_term f x) (subst_term f y).
Proof. unfold pack,ArithmeticRawReplacementTotalBounds.limit;cbn [subst_term];
 rewrite ArithmeticEnvironmentLookupShiftConstruction.limit_subst,ArithmeticRawSubstitutionBounds.limit_subst;reflexivity. Qed.
Lemma post_subst x y f : subst_term f (post x y)=post (subst_term f x) (subst_term f y).
Proof. unfold post;cbn [subst_term];rewrite ArithmeticJointApplicationBounds.limit_subst,
 ArithmeticRawNormalRecoverySyntax.limit_subst,ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma data_subst x y f : subst_term f (ArithmeticFusedZeroBinderBudget.data x y)=
 ArithmeticFusedZeroBinderBudget.data (subst_term f x) (subst_term f y).
Proof. reflexivity. Qed.
Definition two f cost
 (act:forall x y sigma,subst_term sigma (f x y)=f (subst_term sigma x) (subst_term sigma y))
 (depth:height (f (Var 0) (Var 1))=cost) G x y w
 (X:derives G (Le x w)) (Y:derives G (Le y w)) : derives G (Le (f x y) (iterate cost w)).
Proof.
 pose (s:=fun i:nat=>match i with 0=>x|_=>y end).
 assert (B:forall i,derives G (Le (s i) w)) by (intros [|j];[exact X|exact Y]).
 pose proof (expression_bound (f (Var 0) (Var 1)) G s w B) as H;rewrite act,depth in H;exact H.
Defined.
Definition one f cost (act:forall x sigma,subst_term sigma (f x)=f (subst_term sigma x))
 (depth:height (f (Var 0))=cost) G x w (X:derives G (Le x w)) : derives G (Le (f x) (iterate cost w)).
Proof. pose proof (expression_bound (f (Var 0)) G (fun _=>x) w (fun _=>X)) as H;rewrite act,depth in H;exact H. Defined.
Lemma data_height : height (ArithmeticFusedZeroBinderBudget.data (Var 0) (Var 1))=26.
Proof. vm_compute;reflexivity. Qed.
Lemma syntax_height : height (ArithmeticUniformRawReplacement.syntax_limit (Var 0))=106.
Proof. vm_compute;reflexivity. Qed.
Lemma env_height : height (ArithmeticUniformRawReplacement.data_limit (Var 0))=63.
Proof. vm_compute;reflexivity. Qed.
Lemma target_height : height (ArithmeticIteratedEnvironmentBounds.target_limit (Var 0) (Var 1))=133.
Proof. vm_compute;reflexivity. Qed.
Lemma pack_height : height (pack (Var 0) (Var 1))=65.
Proof. vm_compute;reflexivity. Qed.
Lemma post_height : height (post (Var 0) (Var 1))=105.
Proof. vm_compute;reflexivity. Qed.
Definition size_bound G a w (A:derives G (Le a w)) :
 derives G (Le (ArithmeticFusedZeroReentry.size a) (iterate 304 w)).
Proof.
 pose (x:=ArithmeticUniformRawReplacement.syntax_limit a);pose (z:=ArithmeticUniformRawReplacement.data_limit a).
 pose (y:=ArithmeticIteratedEnvironmentBounds.target_limit x z).
 assert (X:derives G (Le x (iterate 106 w))) by (apply (one _ _ ArithmeticUniformRawReplacement.syntax_limit_subst syntax_height);exact A).
 assert (Z:derives G (Le z (iterate 106 w))) by (eapply transitive;
 [apply (one _ _ ArithmeticUniformRawReplacement.data_limit_subst env_height);exact A|apply height_monotone;lia]).
 assert (Y:derives G (Le y (iterate 133 (iterate 106 w)))) by
 (apply (two _ _ ArithmeticIteratedEnvironmentBounds.target_limit_subst target_height);assumption).
 change (derives G (Le (pack x y) (iterate (65+(133+106)) w))).
 rewrite !iterate_add;apply (two _ _ pack_subst pack_height);[eapply transitive;[exact X|apply increasing]|exact Y].
Defined.
Definition price G M d w (BM:derives G (Le M w)) (BH:derives G (Le d w)) :
 derives G (Le (ArithmeticFusedZeroBinderBudget.seed M d) (iterate 435 w)).
Proof.
 pose (a:=ArithmeticFusedZeroBinderBudget.data M d).
 assert (BA:derives G (Le a (iterate 26 w))) by (apply (two _ _ data_subst data_height);assumption).
 change (derives G (Le (post (ArithmeticFusedZeroReentry.size a) a) (iterate (105+(304+26)) w))).
 rewrite !iterate_add;apply (two _ _ post_subst post_height);[apply size_bound;exact BA|eapply transitive;[exact BA|apply increasing]].
Defined.
Definition at_digit G M d h C b T i w W (BM:derives G (Le M w)) (BH:derives G (Le d w))
 (HS:derives G (ArithmeticTowerSyntax.segment h C b T))
 (HI:derives G (Le (ArithmeticTowerFixedIteration.advance 435 i) h))
 (HF:derives G (ArithmeticBoundedDigits.digitF T b i w))
 (HT:derives G (ArithmeticBoundedDigits.digitF T b (ArithmeticTowerFixedIteration.advance 435 i) W)) :
 derives G (Le (ArithmeticFusedZeroBinderBudget.seed M d) W).
Proof. eapply right_equality;[apply ArithmeticEquality.symmetry;exact (ArithmeticTowerFixedIteration.repeated 435 G h C b T i W w HS HI HT HF)|apply price;assumption]. Defined.
End ArithmeticFusedZeroBinderPrice.
Print Assumptions ArithmeticFusedZeroBinderPrice.price.
Print Assumptions ArithmeticFusedZeroBinderPrice.at_digit.
