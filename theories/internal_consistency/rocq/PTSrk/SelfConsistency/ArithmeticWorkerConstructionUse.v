(** Instantiate a recursive construction hypothesis using input bounds only.
    No destination worker fact is among the instantiation premises. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.
Module ArithmeticWorkerConstructionUse.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition replacement G mode P r n E t v k F s
 (HI:derives G (replace_result P r n E t v)) (NE:derives G (source_environment P n E))
 (BK:derives G (Le k (range_bound P))) (BF:derives G (Le F (range_bound P))) (BS:derives G (Le s (range_bound P)))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F))
 (HE:derives G (relation mode P k E F)) (HS:derives G (input mode P k t s)) : derives G (replace_witness P r (Succ n) k F s v).
Proof.
 assert (H1:derives G (replace_range mode P r n E t v)).
 { pose proof (imp_elim _ _ _ HI NE) as H0;destruct mode;[exact (and_left _ _ _ H0)|exact (and_left _ _ _ (and_right _ _ _ H0))|exact (and_right _ _ _ (and_right _ _ _ H0))]. }
 pose (a:=fun i=>match i with 0=>s|1=>F|_=>k end).
 assert (HB:forall i,i<3->derives G (Le (a i) (range_bound P))) by (intros [|[|[|i]]] Hi;try lia;unfold a;assumption).
 pose proof (assigned 3 G (range_bound P) _ a HB H1) as H;rewrite replace_point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) HR) HE) HS).
Defined.
Definition application G P r n f u v k g z
 (HI:derives G (apply_result P r n f u v)) (NF:derives G (normal P n f)) (NU:derives G (normal P n u))
 (BK:derives G (Le k (range_bound P))) (BG:derives G (Le g (range_bound P))) (BZ:derives G (Le z (range_bound P)))
 (HK:derives G (Le k n)) (HF:derives G (shifted P k f g)) (HU:derives G (shifted P k u z)) : derives G (application_witness P r (Succ n) g z k v).
Proof.
 pose proof (imp_elim _ _ _ (imp_elim _ _ _ HI NF) NU) as H1.
 pose (a:=fun i=>match i with 0=>z|1=>g|_=>k end).
 assert (HB:forall i,i<3->derives G (Le (a i) (range_bound P))) by (intros [|[|[|i]]] Hi;try lia;unfold a;assumption).
 pose proof (assigned 3 G (range_bound P) _ a HB H1) as H;rewrite apply_point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HK) HF) HU).
Defined.
Definition substitution G P r m n t u v k s z
 (HI:derives G (substitute_result P r m n t u v)) (NU:derives G (normal P n u))
 (BK:derives G (Le k (range_bound P))) (BS:derives G (Le s (range_bound P))) (BZ:derives G (Le z (range_bound P)))
 (HM:derives G (Eq m Zero)) (HK:derives G (Le k n))
 (HT:derives G (shifted P (Succ k) t s)) (HU:derives G (shifted P k u z)) : derives G (substitution_witness P r Zero (Succ n) s z k v).
Proof.
 pose proof (imp_elim _ _ _ HI NU) as H1.
 pose (a:=fun i=>match i with 0=>z|1=>s|_=>k end).
 assert (HB:forall i,i<3->derives G (Le (a i) (range_bound P))) by (intros [|[|[|i]]] Hi;try lia;unfold a;assumption).
 pose proof (assigned 3 G (range_bound P) _ a HB H1) as H;rewrite substitute_point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HM) HK) HT) HU).
Defined.
End ArithmeticWorkerConstructionUse.
Print Assumptions ArithmeticWorkerConstructionUse.replacement.
Print Assumptions ArithmeticWorkerConstructionUse.application.
Print Assumptions ArithmeticWorkerConstructionUse.substitution.
