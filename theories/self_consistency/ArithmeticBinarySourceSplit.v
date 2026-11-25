(** Split the actual source serialization at any pair, retaining both binary codes and the exact sum of their two payload lengths. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticNumeralDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornCases ArithmeticClauseArguments
 ArithmeticBinaryLengthSyntax ArithmeticBinaryLength ArithmeticBottomContexts.
From PTSrk.SelfConsistency Require Import ArithmeticWitnessAssignments ArithmeticClauseAssignments ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticBinaryLength ArithmeticTypedSourceTreeViews ArithmeticSourcePremiseInduction.
Module ArithmeticBinarySourceSplit.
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

Local Definition atom_reject G tag B R a b p l :
 branch (binary_atom tag) G B R (Succ B) (invoke Binary [pair_term a b;p;l]) Bot.
Proof.
 unfold branch;rewrite ArithmeticBinaryLength.atom_size,raise_zero.
 match goal with |-derives ?C _=>
 pose proof (argument C (binary_atom tag) R (Succ B) Binary [atom tag;Add (numeral 64) (Mul (numeral 2) (atom tag));numeral 6]
   [pair_term a b;p;l] 0 eq_refl (here _ _)) as E end.
 rewrite ArithmeticBinaryLength.atom_size in E;cbn [nth] in E;unfold up in E;rewrite term_identity in E.
 eapply (pair_small _ a b (tag_number tag));[destruct tag;cbv;lia|apply symmetry;exact E].
Defined.

Local Definition atom_branches G tags B R a b p l P :
 branches (map binary_atom tags) G B R (Succ B) (invoke Binary [pair_term a b;p;l]) P.
Proof.
 induction tags as [|tag tags IH];[exact tt|split;[|exact IH]].
 unfold branch;apply false_elim;exact (atom_reject G tag B R a b p l).
Defined.

Definition parts W R a b l pa la pb lb:=And (fact R (Succ W) Binary [a;pa;la])
 (And (fact R (Succ W) Binary [b;pb;lb]) (Eq (Succ (Add la lb)) l)).
Definition split_pair W R a b l:=ArithmeticBoundedQuantifierBlocks.exists_block 4 W
 (parts (up 4 W) (up 4 R) (up 4 a) (up 4 b) (up 4 l) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma parts_rename W R a b l pa la pb lb f : rename_formula f (parts W R a b l pa la pb lb)=parts
 (rename_term f W) (rename_term f R) (rename_term f a) (rename_term f b) (rename_term f l)
 (rename_term f pa) (rename_term f la) (rename_term f pb) (rename_term f lb).
Proof. unfold parts;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma parts_subst W R a b l pa la pb lb s : subst_formula s (parts W R a b l pa la pb lb)=parts
 (subst_term s W) (subst_term s R) (subst_term s a) (subst_term s b) (subst_term s l)
 (subst_term s pa) (subst_term s la) (subst_term s pb) (subst_term s lb).
Proof. unfold parts;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma split_rename W R a b l f : rename_formula f (split_pair W R a b l)=split_pair (rename_term f W) (rename_term f R) (rename_term f a) (rename_term f b) (rename_term f l).
Proof. unfold split_pair;rewrite block_rename,parts_rename,!up_rename;reflexivity. Qed.
Theorem children G W R a b p l (M:derives G (model W R (Succ W))) (F:derives G (fact R (Succ W) Binary [pair_term a b;p;l])) :
 derives G (split_pair W R a b l).
Proof.
 eapply checker;[|exact M|eapply and_left;exact F|eapply and_right;exact F].
 split;[|apply atom_branches];unfold branch;change (local_count binary_pair) with 7;unfold raise;rewrite split_rename.
 pose (xs:=[pair_term (Var 0) (Var 1);Var 2;Succ (Add (Var 4) (Var 6))]).
 pose (q:=invoke Binary [pair_term a b;p;l]).
 match goal with |-derives (?B::?C) _=>pose proof (argument _ binary_pair R (Succ W) Binary xs [pair_term a b;p;l] 0 eq_refl (here C B)) as X;
 pose proof (argument _ binary_pair R (Succ W) Binary xs [pair_term a b;p;l] 2 eq_refl (here C B)) as L;
 pose proof (premise _ binary_pair R (Succ W) q 0 Binary [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here C B)) as A;
 pose proof (premise _ binary_pair R (Succ W) q 1 Binary [Var 1;Var 5;Var 6] ltac:(cbn;lia) eq_refl (here C B)) as D end.
 cbn [xs nth] in X;unfold up in X;rewrite ArithmeticCallSyntax.pair_rename in X.
 eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>match i with 0=>Var 6|1=>Var 5|2=>Var 4|_=>Var 3 end)).
 - intros [|[|[|[|i]]]] Hi;try lia;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - rewrite parts_subst,!assign_up;apply and_intro;[|apply and_intro;[|exact L]].
   + eapply ArithmeticFactTransport.transport;[|exact A]. split;[eapply ArithmeticPairDeductions.first;exact X|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
   + eapply ArithmeticFactTransport.transport;[|exact D]. split;[eapply ArithmeticPairDeductions.second;exact X|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Qed.
End ArithmeticBinarySourceSplit.
Print Assumptions ArithmeticBinarySourceSplit.children.
