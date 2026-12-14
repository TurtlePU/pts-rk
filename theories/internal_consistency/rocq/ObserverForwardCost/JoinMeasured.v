(** Join recursive results at the original lambda, application and argument-list clauses.
    Each strict subproof pays for its own graft before the enclosing pair is assembled. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticPairSquaring ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticFactTransport ArithmeticDigitSubstitution.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftNodes.
From ObserverSubstitution Require Import ForwardBudget ForwardBank CutInduction.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticEnvironmentLiftBudget ArithmeticCallEnvelope ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.

Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation absw:=(unary CAbstraction).
From ObserverContraction Require Export Join.
From ObserverForwardCost Require Import CostLinks WeightViews CostJoin Bank Induction.
Lemma reserve G P tag k a E F u b y q d (M:derives G (Bank.ready P)) (O:derives G (old P (op tag) [a;E;b;q;d]))
 (C:derives G (rawf P Substitute [k;u;b;y])) (A:derives G (aligned P k a E F u)):derives G (price_for P tag a F y q d).
Proof. pose (md:=and_left _ _ _ M). unfold price_for;repeat apply and_intro;
 first [exact (old_field _ _ _ _ 4 O)|eapply transitive;[first [exact (old_field _ _ _ _ 0 O)|exact (raw_field _ _ _ _ 3 C)|exact (old_field _ _ _ _ 3 O)]|component md]|
 eapply transitive;[exact (and_left _ _ _ A)|eapply transitive;[exact (old_field _ _ _ _ 1 O)|component md]]]. Qed.
Ltac carry mv h:=let v:=fresh in pose proof (mv _ h) as v;
 unfold old,new,rawf in v;
 rewrite ?price_ren,?Bank.ready_ren,?CostLinks.link_ren,?CostLinks.funded_ren,?fits_ren,?models_ren,?aligned_ren,?prior_ren,?rebuilt_ren,?fact_rename in v;
 cbn [rename_formula rename_term map] in v;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in v;
 clear h;rename v into h.
Ltac output:=rewrite rebuilt_ren;rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename.
Ltac open_witness h mv e l z row:=eapply use_rebuilt;[exact h|];let j:=fresh "J" in let f:=fresh "f" in intros j f e mv l z row;output.

Lemma record_join G (P:config) (b:bool) a E s q d e (fit:derives G (fits P d e))
 (R:derives G (new P (op b) [a;E;s;q;e]))
 (L:derives G (Le q (new_bound P))->derives G (Le e (new_bound P))->derives G (link (rates P) b q d e)):
 derives G (rebuilt P b a E s q d).
Proof. apply (save _ _ _ _ _ _ _ _ e fit);[apply L;apply ArithmeticDiscreteOrder.reflects;first [exact (field_bound _ _ _ _ _ 3 R)|exact (field_bound _ _ _ _ _ 4 R)]|exact R]. Qed.
Lemma lambda G P a F A b xs q d (M:derives G (Bank.ready P))
 (R:derives G (price_for P true a F (lam A b) (pair_term xs q) (absw d)))
 (Body:derives G (rebuilt P true a (cell F xs) b q d)):
 derives G (rebuilt P true a F (lam A b) (pair_term xs q) (absw d)).
Proof. pose proof (financing _ _ M) as funds;pose proof (and_left _ _ _ M) as md;clear M;rename md into M. open_witness Body mv e l z row;carry mv funds;carry mv M;carry mv R.
 lazymatch type of M with derives ?j (models ?pp)=>assert (base:derives j (Le (atom CAbstraction) (pool pp))) end.
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
   eapply transitive;[component R|component M]]. }
 pose (bound:=pair_fit _ _ _ _ _ _ (seed _ _ (atom CAbstraction) _ base) l).
 eapply record_join;[exact bound|eapply write_lam;[exact M|eapply (spend _ _ true);[exact M|exact R|exact bound]|exact row]|intros Q D;eapply CostJoin.lambda;[exact funds|exact Q|exact D|exact z]].
Qed.
Lemma application G P a F s u xs q d ds (M:derives G (Bank.ready P))
 (R:derives G (price_for P true a F (app s u) q (pair_term xs (pair_term d ds)))) (X:derives G (new P Context [xs]))
 (Fn:derives G (rebuilt P true a F s (pair_term xs q) d)) (Arg:derives G (rebuilt P false a F u xs ds)):
 derives G (rebuilt P true a F (app s u) q (pair_term xs (pair_term d ds))).
Proof. pose proof (financing _ _ M) as funds;pose proof (and_left _ _ _ M) as md;clear M;rename md into M. open_witness Fn mv h l z fn;carry mv funds;carry mv Arg;carry mv R;carry mv X;carry mv M.
 open_witness Arg push t j zz arg;carry push z;carry push funds;carry push l;carry push fn;carry push R;carry push X;carry push M.
 pose (inside:=pair_fit _ _ _ _ _ _ l j).
 lazymatch type of R with derives ?ctx (price_for ?pp _ _ _ _ _ (pair_term ?dom _))=>assert (domfit:derives ctx (Le dom (pool pp))) end.
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|eapply transitive;[component R|component M]]. }
 pose (bound:=pair_fit _ _ _ _ _ _ (seed _ _ (rn f0 (rn f xs)) _ domfit) inside).
 eapply record_join;[exact bound| |].
 - eapply write_app;[exact M|eapply (spend _ _ true);[exact M|exact R|exact bound]|exact X|exact fn|exact arg].
 - intros Q D;eapply CostJoin.application;[exact funds|exact Q|exact D|eapply WeightViews.valid_domain;[|exact X];component M|exact z|exact zz].
Qed.
Lemma cons G P a F b q xs d ds (M:derives G (Bank.ready P))
 (R:derives G (price_for P false a F b (pair_term q xs) (pair_term d ds)))
 (Hd:derives G (rebuilt P true a F b q d)) (Tl:derives G (rebuilt P false a F b xs ds)):
 derives G (rebuilt P false a F b (pair_term q xs) (pair_term d ds)).
Proof. pose proof (financing _ _ M) as funds;pose proof (and_left _ _ _ M) as md;clear M;rename md into M. open_witness Hd mv h l z headrow;carry mv funds;carry mv Tl;carry mv R;carry mv M.
 open_witness Tl push t j zz tailrow;carry push z;carry push funds;carry push l;carry push headrow;carry push R;carry push M.
 pose (bound:=pair_fit _ _ _ _ _ _ l j).
 eapply record_join;[exact bound|eapply write_cons;[exact M|exact (spend _ _ _ _ _ _ _ _ _ M R bound)|exact headrow|exact tailrow]|intros Q D;eapply CostJoin.cons;[exact funds|exact Q|exact D|exact z|exact zz]].
Qed.
