(** Split a literal accepted list of subproofs. The child lengths come from their own binary queries, and each sibling consumes exactly its length and one pairing bit from the same remaining allowance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticNumeralDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornCases ArithmeticClauseArguments
 ArithmeticBinaryLengthSyntax ArithmeticBinaryLength ArithmeticBottomContexts.
From PTSrk.SelfConsistency Require Import ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticBinaryLength ArithmeticTypedSourceTreeViews ArithmeticSourcePremiseInduction.
From PTSrk.SelfConsistency Require Import ArithmeticBinarySourceSplit ArithmeticTypedSourceApplicationRules ArithmeticCallBounds ArithmeticCallSyntax ArithmeticDigitSubstitution ArithmeticFormulaActions.
Module ArithmeticSourceChildBudgets.
Import ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBottomContexts.ArithmeticBottomContexts.

Import ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticBinarySourceSplit.ArithmeticBinarySourceSplit.
Local Definition shifted k (j:nat->term) i:=up k (j i).
Fixpoint names k (j:nat->term) : list term:=match k with 0=>[]|S k=>j 0::names k (fun i=>j (S i)) end.
Lemma names_rename k j f : map (rename_term f) (names k j)=names k (fun i=>rename_term f (j i)).
Proof. revert j;induction k;intro j;[reflexivity|cbn [names map];rewrite IHk;reflexivity]. Qed.
Definition item W R c l j a rest pa la pr lr:=And (Eq (pair_term a rest) c)
 (And (fact R (Succ W) Tree [a;j]) (parts W R a rest l pa la pr lr)).
Lemma item_rename W R c l j a rest pa la pr lr f : rename_formula f (item W R c l j a rest pa la pr lr)=
 item (rename_term f W) (rename_term f R) (rename_term f c) (rename_term f l) (rename_term f j) (rename_term f a)
 (rename_term f rest) (rename_term f pa) (rename_term f la) (rename_term f pr) (rename_term f lr).
Proof. unfold item;cbn [rename_formula];rewrite ArithmeticCallSyntax.pair_rename,fact_rename,parts_rename;reflexivity. Qed.
Lemma item_subst W R c l j a rest pa la pr lr s : subst_formula s (item W R c l j a rest pa la pr lr)=
 item (subst_term s W) (subst_term s R) (subst_term s c) (subst_term s l) (subst_term s j) (subst_term s a)
 (subst_term s rest) (subst_term s pa) (subst_term s la) (subst_term s pr) (subst_term s lr).
Proof. unfold item;cbn [subst_formula];rewrite fact_subst,parts_subst;reflexivity. Qed.
Fixpoint allocation k W R c l (j:nat->term):=match k with 0=>Eq Zero Zero|S k=>
 ArithmeticBoundedQuantifierBlocks.exists_block 6 W
 (And (item (up 6 W) (up 6 R) (up 6 c) (up 6 l) (up 6 (j 0)) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
 (allocation k (up 6 W) (up 6 R) (Var 4) (Var 0) (shifted 6 (fun i=>j (S i))))) end.
Lemma allocation_ext k : forall W R c l j v,(forall i,j i=v i)->allocation k W R c l j=allocation k W R c l v.
Proof. induction k;intros W R c l j v E;[reflexivity|cbn [allocation];rewrite E;f_equal;f_equal;apply IHk;intro i;unfold shifted;rewrite E;reflexivity]. Qed.
Lemma allocation_rename k : forall W R c l j f,rename_formula f (allocation k W R c l j)=
 allocation k (rename_term f W) (rename_term f R) (rename_term f c) (rename_term f l) (fun i=>rename_term f (j i)).
Proof.
 induction k;intros W R c l j f;[reflexivity|cbn [allocation]].
 rewrite block_rename;cbn [rename_formula];rewrite item_rename,IHk,!up_rename;f_equal;f_equal;apply allocation_ext;intro i;apply up_rename.
Qed.
Lemma allocation_subst k : forall W R c l j s,subst_formula s (allocation k W R c l j)=
 allocation k (subst_term s W) (subst_term s R) (subst_term s c) (subst_term s l) (fun i=>subst_term s (j i)).
Proof.
 induction k;intros W R c l j s;[reflexivity|cbn [allocation]].
 rewrite ArithmeticGroundHornSyntax.block_subst;cbn [subst_formula];rewrite item_subst,IHk,!lifted_up;f_equal;f_equal;apply allocation_ext;intro i;apply lifted_up.
Qed.
Definition install G k W R c l j a rest pa la pr lr (P:derives G (item W R c l (j 0) a rest pa la pr lr))
 (A:derives G (allocation k W R rest lr (fun i=>j (S i)))) : derives G (allocation (S k) W R c l j).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ P)) as X;pose proof (and_left _ _ _ X) as FA;pose proof (and_left _ _ _ (and_right _ _ _ X)) as FR.
 eapply (ArithmeticWitnessAssignments.witnesses _ 6 _ _ (fun i=>match i with 0=>lr|1=>pr|2=>la|3=>pa|4=>rest|_=>a end)).
 - intros [|[|[|[|[|[|z]]]]]] E;try lia;apply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ _ _ 2 FR)|exact (field_bound _ _ _ _ _ 1 FR)|exact (field_bound _ _ _ _ _ 2 FA)|
    exact (field_bound _ _ _ _ _ 1 FA)|exact (field_bound _ _ _ _ _ 0 FR)|exact (field_bound _ _ _ _ _ 0 FA)].
 - cbn [subst_formula];rewrite item_subst,allocation_subst,!assign_up;apply and_intro;[exact P|].
   erewrite allocation_ext;[exact A|intro i;apply assign_up].
Defined.
Theorem split_list k : forall G W R cs p l j,
 derives G (model W R (Succ W))->derives G (fact R (Succ W) Children [cs;codes (names k j)])->
 derives G (fact R (Succ W) Binary [cs;p;l])->derives G (allocation k W R cs l j).
Proof.
 induction k;intros G W R cs p l j M F B;[apply eq_reflexivity|].
 pose proof (push 2 W G _ M) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ B) as PB;unfold raise in PB;rewrite fact_rename in PB;cbn [map] in PB.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (unpack_head G W R cs (j 0) (codes (names k (fun i=>j (S i)))) M F)].
 unfold raise;rewrite allocation_rename.
 match goal with |-derives (?F::?C) _=>pose proof (here C F) as H end.
 match goal with |-derives ?J _=>assert (Z:derives J (split_pair (up 2 W) (up 2 R) (Var 1) (Var 0) (up 2 l))) end.
 { eapply children;[apply under;exact PM|]. eapply ArithmeticFactTransport.transport;[|apply under;exact PB].
   split;[apply symmetry;eapply and_left;exact H|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]. }
 pose proof (push 4 (up 2 W) _ _ H) as HH;unfold raise in HH;rewrite head_point_rename in HH.
 match goal with |-derives (?D::?J) _=>pose proof (push 4 (up 2 W) _ _ (under J D _ PM)) as KM end;unfold raise in KM;rewrite model_rename in KM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Z];unfold raise;rewrite allocation_rename.
 eapply (install _ k _ _ _ _ _ (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply and_intro;[apply under;eapply and_left;exact HH|apply and_intro;[apply under;eapply and_left;eapply and_right;exact HH|apply here]].
 - eapply IHk;[apply under;exact KM| |eapply and_left;eapply and_right;apply here].
   apply under;pose proof (and_right _ _ _ (and_right _ _ _ HH)) as R';eapply ArithmeticFactTransport.transport;[|exact R'];split;[apply eq_reflexivity|split;[|exact tt]]. unfold up;rewrite !ArithmeticTypedSourceApplicationRules.codes_rename,!names_rename;apply eq_reflexivity.
Qed.
End ArithmeticSourceChildBudgets.
Print Assumptions ArithmeticSourceChildBudgets.split_list.
