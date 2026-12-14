(** The counted substitution transport computes substitutes of both pairs
    of operands. Compare them with the two independent source witnesses,
    and retain the resulting Standard prefix with its original scope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardChainSyntax ArithmeticReadbackCommonChain
 ArithmeticSubstitutionReadbackSquare ArithmeticConstructedSubstitutionSyntax ArithmeticCountedModelBounds ArithmeticStandardSubstitutionBudget
 ArithmeticSubstitutionScope ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticSubstitutionFunctionality ArithmeticFactTransport
 ArithmeticTermNodesProgram ArithmeticDiscreteOrder ArithmeticProductComparison ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStandardProgram ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSourceSubstitutionPrefixPoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation common:=ArithmeticStandardChainSyntax.common.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation subW:=ArithmeticCountedModelBounds.sub.
Local Abbreviation nodes:=ArithmeticCountedModelBounds.nodes.
Local Abbreviation charge:=ArithmeticStandardSubstitutionBudget.charge.
Local Abbreviation cost:=ArithmeticReadbackCommonChain.counted.
Local Abbreviation cap:=ArithmeticSubstitutionReadbackSquare.capacities.
Local Abbreviation point:=ArithmeticConstructedSubstitutionSyntax.point.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let k:=constr:(and_right _ _ _ H) in get k].
Definition subrow W R x t s:=fact R (Succ W) Substitute [Zero;x;t;s].
Definition scopes (p:fs):=And (fact (p 1) (Succ(p 0)) Scope [Succ(p 11);p 14]) (fact (p 1) (Succ(p 0)) Scope [p 11;p 12]).
Definition sources (p:fs):=And (model (p 2) (p 3) (Succ(p 2))) (And (subrow (p 2) (p 3) (p 12) (p 14) (p 16))
 (And (model (p 4) (p 5) (Succ(p 4))) (subrow (p 4) (p 5) (p 13) (p 15) (p 17)))).
Definition setup (p:fs):=And (model (p 0) (p 1) (Succ(p 0))) (And (common (p 6) (p 7) (p 8) (p 9) (p 10))
 (And (cap (p 0) (p 6)) (And (Le (p 2) (p 6)) (And (Le (p 4) (p 6)) (And (sources p) (scopes p)))))).
Definition result (p:fs):=And (fact (p 7) (Succ(p 6)) Scope [p 11;p 16])
 (cost (p 6) (p 10) (p 11) (p 16) (charge (p 18) (nodes(p 0)) (p 19)) (p 17)).
Lemma sources_ren p f:rename_formula f (sources p)=sources (ren f p).
Proof. unfold sources,subrow;cbn [rename_formula];rewrite !model_rename,!fact_rename;reflexivity. Qed.
Lemma setup_ren p f:rename_formula f (setup p)=setup (ren f p).
Proof. unfold setup,scopes;cbn [rename_formula];rewrite model_rename,ArithmeticStandardChainSyntax.common_rename,ArithmeticSubstitutionReadbackSquare.capacities_rename,sources_ren,!fact_rename;reflexivity. Qed.
Lemma result_ren p f:rename_formula f (result p)=result (ren f p).
Proof. unfold result;cbn [rename_formula];rewrite fact_rename,ArithmeticReadbackCommonChain.counted_rename;unfold charge;cbn [rename_term];rewrite ArithmeticCountedModelBounds.nodes_rename;reflexivity. Qed.
Definition compare G W Z B D R U x t a s (WD:derives G (model W D (Succ W))) (BR:derives G (model B R (Succ B))) (ZU:derives G (model Z U (Succ Z)))
 (WZ:derives G (Le W Z)) (BZ:derives G (Le B Z)) (A:derives G (subrow W D x t a)) (S:derives G (subrow B R x t s)):derives G (Eq a s).
Proof. eapply (ArithmeticSubstitutionFunctionality.substitution_unique G Z U Zero x t);[exact ZU|eapply ArithmeticModelCarrier.original_fact;[exact WZ|exact WD|exact ZU|exact A]|
 eapply ArithmeticModelCarrier.original_fact;[exact BZ|exact BR|exact ZU|exact S]]. Defined.
Definition extend G B S n s u v l k (UV:derives G (Eq u v)) (LK:derives G (Le l k)) (H:derives G (cost B S n s l u)):derives G (cost B S n s k v).
Proof.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite ArithmeticReadbackCommonChain.counted_rename.
 match goal with |-derives (?A::?K) _=>assert (m:ArithmeticFusedZeroFrameWitnesses.move G (A::K) Datatypes.S) by (intros F Y;apply under,renaming;exact Y);pose proof (here K A) as z end.
 eapply (ArithmeticReadbackCommonChain.counted_intro _ _ _ _ _ _ _ (Var 0));[eapply transitive;[eapply and_left;exact z|exact (m _ LK)]|].
 eapply (ArithmeticFactTransport.transport _ _ _ _ [shift_term n;shift_term s;Var 0;shift_term u]);[repeat split;first [apply eq_reflexivity|exact (m _ UV)]|eapply and_right;exact z].
Defined.
Definition from_point G p i l D T R N H S a b z (F:derives G (setup p)) (I:derives G (Le i (p 18))) (L:derives G (Le l (p 19)))
 (Y:derives G (point (p 0) (p 11) Zero (p 12) (p 13) l (p 14) i (p 15) D T R N H S a b z)):derives G (result p).
Proof.
 pose proof (and_left _ _ _ F) as orig;pose proof (and_left _ _ _ (and_right _ _ _ F)) as mc.
 pose proof (and_right _ _ _ (and_right _ _ _ F)) as f;pose proof (and_left _ _ _ f) as capacity;pose proof (and_right _ _ _ f) as f0.
 pose proof (and_right _ _ _ (and_right _ _ _ f0)) as info;pose proof (and_left _ _ _ info) as src;pose proof (and_right _ _ _ info) as scope.
 pose proof (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ mc) as target.
 pose proof (and_left _ _ _ capacity) as WX;pose proof (and_left _ _ _ (and_right _ _ _ capacity)) as SX.
 pose proof (ArithmeticScopeCarrier.carrier_bound _ _ _ SX) as XZ.
 pose proof Y as a0;do 6 apply and_right in a0;pose proof (and_left _ _ _ a0) as ra;pose proof (and_right _ _ _ a0) as b0.
 pose proof (and_left _ _ _ b0) as rb;pose proof (and_right _ _ _ b0) as rest.
 pose proof (compare G (subW(p 0)) (p 6) (p 2) D (p 3) (p 7) (p 12) (p 14) a (p 16) (and_left _ _ _ Y) (and_left _ _ _ src)
 target XZ (and_left _ _ _ f0) ra (and_left _ _ _ (and_right _ _ _ src))) as ea.
 pose proof (and_right _ _ _ (and_right _ _ _ src)) as dst.
 pose proof (compare G (subW(p 0)) (p 6) (p 4) D (p 5) (p 7) (p 13) (p 15) b (p 17) (and_left _ _ _ Y) (and_left _ _ _ dst)
 target XZ (and_left _ _ _ (and_right _ _ _ f0)) rb (and_right _ _ _ dst)) as eb.
 apply and_intro.
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [p 11;a]);[repeat split;first [apply eq_reflexivity|exact ea]|].
   eapply (ArithmeticSubstitutionScope.scope_substitute G (subW(p 0)) (p 6) D (p 7) (p 11) Zero (p 12) (p 14) a);
   [exact SX|eapply and_left;exact Y|exact target|apply zero| | |exact ra].
   + eapply ArithmeticModelCarrier.original_fact;[exact WX|exact orig|eapply and_left;exact Y|eapply and_left;exact scope].
   + eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[exact WX|exact XZ]|exact orig|exact target|eapply and_right;exact scope].
 - eapply (extend _ _ _ _ _ b _ (charge i z l));[exact eb| |].
   + apply ArithmeticAdditionOrder.monotone;[exact I|apply ArithmeticProductComparison.monotone;[|exact L]].
     apply ArithmeticDiscreteOrder.reflects;exact (field_bound G T (Succ(nodes(p 0))) Context [p 15;z] 1 (and_left _ _ _ rest)).
   + eapply (ArithmeticSubstitutionReadbackSquare.counted_transport G (p 0) R N H S (p 6) (p 7) (p 8) (p 9) (p 10));[|exact mc|do 2 eapply and_right;exact capacity|exact ea|eapply and_right;exact rest].
     unfold chain;apply and_intro;[|apply and_intro;[|apply and_intro]];get Y.
Defined.
End ArithmeticSourceSubstitutionPrefixPoint.
Print Assumptions ArithmeticSourceSubstitutionPrefixPoint.from_point.
