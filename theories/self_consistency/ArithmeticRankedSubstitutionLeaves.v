(** A selected variable copies the full rank decoration of the shifted
    argument. The same selection certificate can be reused at every copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCallBounds ArithmeticNormalConstructors ArithmeticOperationLeaves ArithmeticSelectedStampViews ArithmeticRankedSubstitutionVariable ArithmeticRankStampBudget ArithmeticRankStampConstructors ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionBounds ArithmeticRankedSubstitutionRequest.
Module ArithmeticRankedSubstitutionLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionBounds.ArithmeticRankedSubstitutionBounds ArithmeticRankedSubstitutionRequest.ArithmeticRankedSubstitutionRequest.
Local Abbreviation one:=(Succ Zero).
Definition slots new m name g i:=nth i [new;m;name;g] Zero.
Definition copy_at G p bit s k j m x u name (F:request G p (Leaf bit) s k j m x u)
 (E:derives G (Eq u (unary (ArithmeticNormalConstructors.leaf_tag bit) name))):derives G (payload p m u (grade (Leaf bit) s) Zero (grade (Leaf bit) s) Zero).
Proof.
 pose (r:=Leaf bit);pose (R:=setup (node F));pose proof (scope_eq _ _ _ _ _ E (scope F)) as c.
 pose proof (fixed G p r s 4 (node F)) as gb;pose proof (ArithmeticRankStampBudget.field G (p 8) u (grade r s) gb) as fit.
 pose proof (ArithmeticRankStampBudget.field G (p 8) (unary (ArithmeticNormalConstructors.leaf_tag bit) name) (grade r s) gb) as fit'.
 assert (nm:derives G (Le name (p 8))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact (scope_size _ _ _ _ 1 R c)]).
 assert (local:forall i,i<arity r->derives G (Le (slots (p 9) m name (grade r s) i) (p 4))).
 { intros i e;eapply transitive;[|exact (base G p R)];destruct i as [|[|[|[|i]]]];[eapply and_left;do 2 eapply and_right;exact (numeric R)|exact (scope_size _ _ _ _ 0 R c)|exact nm|exact gb|destruct i;apply zero]. }
 pose proof (ArithmeticRankedSubstitutionBounds.head G p m _ (grade r s) (grade r s) Zero R c fit' gb (zero _ _)) as bound.
 assert (z:derives G (fact (p 5) (p 4) (p 9) m u (grade r s) (grade r s) Zero)).
 { destruct bit.
   all:eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticRankStampConstructors.install G r (dst p) (slots (p 9) m name (grade r s)) (target_model R) local bound (eq_reflexivity G Zero) c)].
   all:split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact E|repeat split;first [apply eq_reflexivity|exact tt]]]].
 }
 apply and_intro;[exact fit|apply and_intro;[exact z|apply own,or_left,eq_reflexivity]].
Defined.
Definition copy G p bit s k j m x u name (F:request G p (Leaf bit) s k j m x u)
 (E:derives G (Eq u (unary (ArithmeticNormalConstructors.leaf_tag bit) name))):output G p (Leaf bit) s m u.
Proof. apply (close G p m u _ _ (grade (Leaf bit) s) Zero);exact (copy_at G p bit s k j m x u name F E). Defined.
Definition hit_at G p s k j m x u (F:request G p (Leaf true) s k j m x u) (N:derives G (ArithmeticCheckerFacts.fact (p 14) (Succ(p 13)) Natural [s 2;k])) (E:derives G (Eq x u)):derives G (payload p m u (s 3) Zero (p 11) (p 12)).
Proof.
 pose (R:=setup (node F));pose proof (ArithmeticSelectedStampViews.variable_across G (p 18) (p 19) (p 20) (p 21) (p 13) (p 14) (s 1) k (s 2) (s 3) (p 10) (selection_original R) (operation_model R) (selection_model R) (selected F) N) as gr.
 pose proof (image_now G p j m x R (argument F) (scope_eq G p m u x (symmetry _ _ _ E) (scope F))) as im.
 assert (z:derives G (fact (p 5) (p 4) (p 9) m u (p 11) (s 3) (p 12))).
 { eapply ArithmeticFactTransport.transport;[|exact im];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact E|split;[apply eq_reflexivity|split;[apply symmetry;exact gr|split;[apply eq_reflexivity|exact tt]]]]]]. }
 apply and_intro;[|apply and_intro];[apply ArithmeticRankStampBudget.field;eapply and_left;do 3 eapply and_right;exact (numeric R)|exact z|].
 apply and_intro;[eapply and_left;exact (safe_argument R)|apply imp_intro,or_right;eapply left_equality;[apply under,symmetry;exact gr|eapply imp_elim;[eapply and_right;apply under;exact (safe_argument R)|apply here]]].
Defined.
Definition hit G p s k j m x u (F:request G p (Leaf true) s k j m x u) (N:derives G (ArithmeticCheckerFacts.fact (p 14) (Succ(p 13)) Natural [s 2;k])) (E:derives G (Eq x u)):output G p (Leaf true) s m u.
Proof. apply (close G p m u _ _ (p 11) (p 12));exact (hit_at G p s k j m x u F N E). Defined.
Theorem run G p bit s k j m x u (F:request G p (Leaf bit) s k j m x u):output G p (Leaf bit) s m u.
Proof.
 destruct bit;[|eapply copy;[exact F|eapply ArithmeticOperationLeaves.substitution_sort_value;[exact (operation_model (setup(node F)))|exact (substitution F)]]].
 unfold output;eapply (ArithmeticRankedSubstitutionVariable.view G (p 13) (p 14) k x (s 2) u);[exact (operation_model (setup(node F)))|exact (substitution F)| |].
 - intros K f name b E;rewrite result_rename;eapply copy;[exact (lift G p (Leaf true) s k j m x u K f b F)|exact E].
 - intros K f b N E;rewrite result_rename;eapply hit;[exact (lift G p (Leaf true) s k j m x u K f b F)|exact N|exact E].
Qed.
End ArithmeticRankedSubstitutionLeaves.
Print Assumptions ArithmeticRankedSubstitutionLeaves.run.
