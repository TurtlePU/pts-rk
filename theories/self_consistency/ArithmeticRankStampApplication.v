(** The original atomic-head premise rules out a contraction at a normal
    application. Its two children retain the inequalities at their grades. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticRankStampConstructors
 ArithmeticRankStampBudget ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankedRedexProgram ArithmeticFactTransport.
Module ArithmeticRankStampApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankStampWitness.ArithmeticRankStampWitness ArithmeticRankStampNodes.ArithmeticRankStampNodes.
Definition application_at G P Z n D x y T g l r i j h h' (Z0:derives G (graph P Z))
 (TY:derives G (typing P n D (binary TApp x y) T)) (BG:derives G (Le g (width P))) (AT:derives G (atomic P n x))
 (L:derives G (payload P Z n x i l h)) (R:derives G (payload P Z n y j r h'))
 (LT:derives G (Le (Succ j) i)) (LE:derives G (Le g i)):derives G (payload P Z n (binary TApp x y) g (app_stamp g l r) Zero).
Proof.
 assert (BT:derives G (Le (binary TApp x y) (normal_bound P))) by (exact (visible _ _ _ _ _ _ 2 TY)).
 assert (BN:derives G (Le n (width P))) by (apply width_le;exact (visible _ _ _ _ _ _ 0 TY)).
 pose proof (ArithmeticRankStampBudget.application G (width P) x y g l r BG (and_left _ _ _ L) (and_left _ _ _ R)) as fit.
 pose proof (and_left _ _ _ (and_right _ _ _ L)) as EL;pose proof (and_left _ _ _ (and_right _ _ _ R)) as ER.
 pose proof (imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ L)) AT) as EH.
 assert (EL0:derives G (entry P Z n x l i Zero)).
 { eapply ArithmeticFactTransport.transport;[|exact EL];repeat split;first [apply eq_reflexivity|exact EH|exact tt]. }
 apply and_intro;[exact fit|apply and_intro;[|apply imp_intro,eq_reflexivity]].
 pose (s:=locals n x y l r i j h' Zero g Zero).
 eapply (ArithmeticRankStampConstructors.install G (Application false) (params P Z) s);[exact Z0| | |
 apply and_intro;[exact LT|apply and_intro;[exact LE|apply eq_reflexivity]]|split;[exact EL0|exact ER]].
 - intros z H;do 11 (destruct z as [|z];[cbn [s locals params];first [apply capacity;first [apply zero|exact BN|exact BG]|
    exact (used _ _ _ _ _ _ _ _ 2 EL)|exact (used _ _ _ _ _ _ _ _ 2 ER)|exact (used _ _ _ _ _ _ _ _ 3 EL)|exact (used _ _ _ _ _ _ _ _ 3 ER)|
    exact (used _ _ _ _ _ _ _ _ 4 EL)|exact (used _ _ _ _ _ _ _ _ 4 ER)|exact (used _ _ _ _ _ _ _ _ 5 ER)]|]);cbn in H;lia.
 - eapply ArithmeticRankStampBudget.query_bound;[apply zero|exact BN|apply width_le;exact BT|exact BT|exact fit|exact BG|apply zero].
Qed.
Definition application G P Z n D x y T g l r i j h h' (Z0:derives G (graph P Z))
 (TY:derives G (typing P n D (binary TApp x y) T)) (BG:derives G (Le g (width P))) (AT:derives G (atomic P n x))
 (L:derives G (payload P Z n x i l h)) (R:derives G (payload P Z n y j r h'))
 (LT:derives G (Le (Succ j) i)) (LE:derives G (Le g i)):derives G (output P Z n (binary TApp x y) g).
Proof. eapply close;exact (application_at G P Z n D x y T g l r i j h h' Z0 TY BG AT L R LT LE). Qed.
End ArithmeticRankStampApplication.
Print Assumptions ArithmeticRankStampApplication.application.
