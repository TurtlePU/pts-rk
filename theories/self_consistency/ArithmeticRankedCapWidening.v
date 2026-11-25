(** Raising the redex cap leaves each numeric grade, stamp and head flag
    unchanged. The original syntax observer is reused for the leaf guards. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampConstructors ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankStampShiftFrame ArithmeticSourceModelWitnesses.
Module ArithmeticRankedCapWidening.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition cap B c:=let w:=Add B c in query w w w w w w.
Definition slots (B Z R m T U c:term) i:=match i with 0=>B|1=>Z|2=>R|3=>m|4=>T|5=>U|_=>c end.
Definition target (p:fs) i:=match i with 0=>p 4|1=>p 5|_=>p i end.
Definition action (p:fs) d n t l g h:=Imp (Le d (p 6)) (fact (p 5) (p 4) (p 6) n t l g h).
Lemma cap_rename B c f:rename_term f (cap B c)=cap (rename_term f B) (rename_term f c).
Proof. unfold cap,query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply bounded_imp;[constructor|apply ArithmeticCheckerFacts.fact_bounded]))
 (fun p q d n t l g h E=>ltac:(unfold action;repeat rewrite E;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [rename_formula];rewrite fact_rename;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action;cbn [subst_formula];rewrite fact_subst;reflexivity)).
Definition put (p s:fs) i:=match i with 0=>p 6|_=>s i end.
Definition constraints_up G p k s (O:derives G (constraints k s)) (C:derives G (Le (s 0) (p 6))):derives G (constraints k (put p s)).
Proof. destruct k as [[]|[]|[]];try exact O. apply and_intro;[eapply and_left;exact O|apply and_intro;[eapply and_left;eapply and_right;exact O|apply and_intro;[eapply transitive;[eapply and_left;do 2 eapply and_right;exact O|exact C]|apply eq_reflexivity]]]. Defined.
Definition rebuild G p k s (MT:derives G (model_at (target p))) (H:derives G (Le (cap (p 0) (p 6)) (p 4)))
 (B:forall i,i<arity k->derives G (Le (s i) (p 0))) (C:derives G (Le (s 0) (p 6)))
 (T:derives G (constraints k s)) (O:derives G (entry p (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k))) (D:data G k p s)
 (I:ArithmeticRankedOccurrenceInduction.mapped G motive k p s):derives G (fact (p 5) (p 4) (p 6) (s 1) (source k s) (stamp k s) (grade k s) (flag k)).
Proof.
 set (w:=Add (p 0) (p 6));pose proof (ArithmeticAdditionCancellation.extend_right G (p 0) (p 6)) as old;pose proof (ArithmeticDigitBounds.extend_left G (p 0) (p 6)) as fresh.
 assert (W:derives G (Le w (p 4))) by (eapply transitive;[exact (ArithmeticCallBounds.call_field G Context (repeat w 6) 0)|exact H]).
 assert (field:forall i,derives G (Le (nth i [s 0;s 1;source k s;stamp k s;grade k s;flag k] Zero) w)).
 { intros i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 0)) Context [s 0;s 1;source k s;stamp k s;grade k s;flag k] i O)|exact old]. }
 assert (bc:forall i,i<arity k->derives G (Le (put p s i) (p 4))) by (intros [|i] e;eapply transitive;[exact fresh|exact W|eapply transitive;[apply B;exact e|exact old]|exact W]).
 assert (hc:derives G (Le (query (p 6) (s 1) (source k s) (stamp k s) (grade k s) (flag k)) (p 4))).
 { eapply transitive;[|exact H];unfold cap,query,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|exact fresh|exact (field 1)|exact (field 2)|exact (field 3)|exact (field 4)|exact (field 5)]. }
 pose proof (constraints_up G p k s T C) as tests.
 destruct k as [[]|[]|[]].
 all:eapply (ArithmeticRankStampConstructors.install G _ (target p) (put p s) MT bc hc tests).
 1-2:exact D.
 all:destruct I as [a b];split;[exact (imp_elim _ _ _ a C)|exact (imp_elim _ _ _ b C)].
Defined.
Definition local G p (MT:derives G (model_at (target p))) (H:derives G (Le (cap (p 0) (p 6)) (p 4))):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g h B ed en et el eg eh T D I O;apply imp_intro.
 match goal with |-derives (?L::?J) _=>set (K:=L::J);pose proof (here J L) as c end.
 assert (occ:derives G (entry p (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k))) by (eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply symmetry;assumption|exact tt]).
 assert (dl:data K k p s) by (destruct k as [[]|[]|[]];try (apply under;exact D);destruct D as [x y];split;apply under;assumption).
 assert (il:ArithmeticRankedOccurrenceInduction.mapped K motive k p s) by (destruct k as [[]|[]|[]];try exact tt;destruct I as [x y];split;apply under;assumption).
 pose proof (rebuild K p k s (under _ _ _ MT) (under _ _ _ H) (fun i e=>under _ _ _ (B i e)) (left_equality _ _ _ _ (symmetry _ _ _ (under _ _ _ ed)) c) (under _ _ _ T) (under _ _ _ occ) dl il) as v.
 eapply ArithmeticFactTransport.transport;[|exact v];split;[apply eq_reflexivity|split;[apply under;exact en|split;[apply under;exact et|split;[apply under;exact el|split;[apply under;exact eg|split;[apply under;exact eh|exact tt]]]]]].
Defined.
Theorem widen G B Z R m V T old new n t l g h (M:derives G (model B R m Z)) (N:derives G (model V R m T))
 (O:derives G (fact Z B old n t l g h)) (C:derives G (Le old new)) (W:derives G (Le (cap B new) V)):derives G (fact T V new n t l g h).
Proof.
 set (p:=slots B Z R m V T new). eapply imp_elim;[|exact C]. eapply (ArithmeticRankedOccurrenceInduction.run G motive p old n t l g h);[exact M| |exact O].
 intros K f b;pose proof (b _ N) as n0;rewrite model_rename in n0;pose proof (b _ W) as w;cbn [rename_formula] in w;rewrite cap_rename in w;exact (local K (ren f p) n0 w).
Qed.
End ArithmeticRankedCapWidening.
Print Assumptions ArithmeticRankedCapWidening.widen.
