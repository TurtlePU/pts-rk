(** Join recursive results at the original lambda, application and argument-list clauses.
    Each strict subproof pays for its own graft before the enclosing pair is assembled. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticPairSquaring ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticArgumentPruning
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
Definition price_for P (tag:bool) a F y q d:=And (Le a (pool P)) (And (Le F (pool P)) (And (Le y (pool P)) (And (Le q (pool P)) (Le d (old_bound P))))).
Lemma price_ren P tag a F y q d f:rename_formula f (price_for P tag a F y q d)=
 price_for (map_terms (rn f) P) tag (rn f a) (rn f F) (rn f y) (rn f q) (rn f d).
Proof. reflexivity. Qed.
Lemma price_sub P tag a F y q d s:subst_formula s (price_for P tag a F y q d)=
 price_for (map_terms (subst_term s) P) tag (subst_term s a) (subst_term s F) (subst_term s y) (subst_term s q) (subst_term s d).
Proof. reflexivity. Qed.
Lemma reserve G P tag k a E F u b y q d (M:derives G (ForwardBank.ready P)) (O:derives G (old P (op tag) [a;E;b;q;d]))
 (C:derives G (rawf P Substitute [k;u;b;y])) (A:derives G (aligned P k a E F u)):derives G (price_for P tag a F y q d).
Proof. pose (md:=and_left _ _ _ M). unfold price_for;repeat apply and_intro;
 first [exact (old_field _ _ _ _ 4 O)|eapply transitive;[first [exact (old_field _ _ _ _ 0 O)|exact (raw_field _ _ _ _ 3 C)|exact (old_field _ _ _ _ 3 O)]|component md]|
 eapply transitive;[exact (and_left _ _ _ A)|eapply transitive;[exact (old_field _ _ _ _ 1 O)|component md]]]. Qed.
Lemma spend G P tag a F y q d e (M:derives G (models P)) (R:derives G (price_for P tag a F y q d)) (L:derives G (fits P d e)):
 derives G (Le (invoke (op tag) [a;F;y;q;e]) (new_bound P)).
Proof. apply price;[exact M|cbn;lia|];repeat split;first [exact tt|apply field;component R|eapply destination;[component R|exact L]]. Qed.
Ltac carry mv h:=let v:=fresh in pose proof (mv _ h) as v;
 unfold old,new,rawf in v;
 rewrite ?price_ren,?ForwardBank.ready_ren,?fits_ren,?models_ren,?aligned_ren,?prior_ren,?rebuilt_ren,?fact_rename in v;
 cbn [rename_formula rename_term map] in v;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in v;
 clear h;rename v into h.
Ltac output:=rewrite rebuilt_ren;rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename.
Ltac open_witness h mv e l row:=eapply use_rebuilt;[exact h|];let j:=fresh "J" in let f:=fresh "f" in intros j f e mv l row;output.

Lemma pair_fit G P x y h t (H:derives G (fits P x h)) (T:derives G (fits P y t)):
 derives G (fits P (pair_term x y) (pair_term h t)).
Proof.
 pose (m:=Add x y).
 assert (lx:derives G (Le x m)) by (apply ArithmeticAdditionCancellation.extend_right).
 assert (ly:derives G (Le y m)) by (eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionCancellation.extend_right]).
 assert (parent:derives G (Le (Succ m) (pair_term x y))).
 { unfold m,pair_term;eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticPairDeductions.square_lower|].
   eapply transitive;[apply ArithmeticPairDeductions.tag_margin|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.monotone;exact parent|].
 apply ForwardBudget.pair_next;eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.monotone;exact lx|exact H|apply ArithmeticEnvironmentLiftBudget.monotone;exact ly|exact T].
Qed.
Lemma lambda G P a F A b xs q d (M:derives G (models P))
 (R:derives G (price_for P true a F (lam A b) (pair_term xs q) (absw d)))
 (Body:derives G (rebuilt P true a (cell F xs) b q d)):
 derives G (rebuilt P true a F (lam A b) (pair_term xs q) (absw d)).
Proof. open_witness Body mv e l row;carry mv M;carry mv R.
 lazymatch type of M with derives ?j (models ?pp)=>assert (base:derives j (Le (atom CAbstraction) (pool pp))) end.
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
   eapply transitive;[component R|component M]]. }
 pose (bound:=pair_fit _ _ _ _ _ _ (seed _ _ (atom CAbstraction) _ base) l).
 eapply save;[exact bound|eapply write_lam;[exact M|eapply (spend _ _ true);[exact M|exact R|exact bound]|exact row]].
Qed.
Lemma application G P a F s u xs q d ds (M:derives G (models P))
 (R:derives G (price_for P true a F (app s u) q (pair_term xs (pair_term d ds)))) (X:derives G (new P Context [xs]))
 (Fn:derives G (rebuilt P true a F s (pair_term xs q) d)) (Arg:derives G (rebuilt P false a F u xs ds)):
 derives G (rebuilt P true a F (app s u) q (pair_term xs (pair_term d ds))).
Proof. open_witness Fn mv h l fn;carry mv Arg;carry mv R;carry mv X;carry mv M.
 open_witness Arg push t j arg;carry push l;carry push fn;carry push R;carry push X;carry push M.
 pose (inside:=pair_fit _ _ _ _ _ _ l j).
 lazymatch type of R with derives ?ctx (price_for ?pp _ _ _ _ _ (pair_term ?dom _))=>assert (domfit:derives ctx (Le dom (pool pp))) end.
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|eapply transitive;[component R|component M]]. }
 pose (bound:=pair_fit _ _ _ _ _ _ (seed _ _ (rn f0 (rn f xs)) _ domfit) inside).
 eapply save;[exact bound|].
 eapply write_app;[exact M|eapply (spend _ _ true);[exact M|exact R|exact bound]|exact X|exact fn|exact arg].
Qed.
Lemma cons G P a F b q xs d ds (M:derives G (models P))
 (R:derives G (price_for P false a F b (pair_term q xs) (pair_term d ds)))
 (Hd:derives G (rebuilt P true a F b q d)) (Tl:derives G (rebuilt P false a F b xs ds)):
 derives G (rebuilt P false a F b (pair_term q xs) (pair_term d ds)).
Proof. open_witness Hd mv h l headrow;carry mv Tl;carry mv R;carry mv M.
 open_witness Tl push t j tailrow;carry push l;carry push headrow;carry push R;carry push M.
 pose (bound:=pair_fit _ _ _ _ _ _ l j).
 eapply save;[exact bound|eapply write_cons;[exact M|exact (spend _ _ _ _ _ _ _ _ _ M R bound)|exact headrow|exact tailrow]].
Qed.
