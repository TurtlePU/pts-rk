(** Reobserve the very same stamp, grade, flag and cap at a destination
    bounded only by the present raw scope, the cap and the stamp. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticScopeViews ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticRankedCompaction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation cap:=ArithmeticRankedCompactRows.cap.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Definition slots (old Z R m V T W U B:term) (i:nat):=match i with 0=>old|1=>Z|2=>R|3=>m|4=>V|5=>T|6=>W|7=>U|_=>B end.
Definition target (p:fs) (i:nat):=match i with 0=>p 4|1=>p 5|2=>p 7|_=>Succ(p 6) end.
Definition scope (p:fs) n t:=ArithmeticCheckerFacts.fact (p 7) (Succ (p 6)) Scope [n;t].
Definition action (p:fs) d n t l g h:=Imp (And (Le d (p 8)) (And (scope p n t) (Le l (p 8)))) (fact (p 5) (p 4) d n t l g h).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(unfold action,scope;repeat first [apply bounded_imp|apply bounded_and|apply ArithmeticCheckerFacts.fact_bounded|constructor]))
 (fun p q d n t l g h E=>ltac:(unfold action,scope;repeat rewrite E;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,scope;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,fact_rename;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,scope;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,fact_subst;reflexivity)).
Definition children G p k s (I:ArithmeticRankedOccurrenceInduction.mapped G motive k p s)
 (M:derives G (raw (p 6) (p 7) (Succ(p 6)))) (C:derives G (Le (s 0) (p 8)))
 (S0:derives G (scope p (s 1) (source k s))) (L:derives G (Le (stamp k s) (p 8))):data G k (target p) s.
Proof.
 destruct k as [b|b|b];[exact S0| |].
 all:match type of I with ArithmeticRankedOccurrenceInduction.mapped _ _ ?k _ _=>pose proof (ArithmeticRankedCompactRows.stamp_parts G k s Logic.I) as sides;pose proof (ArithmeticScopeViews.node_children G (node k) (p 6) (p 7) (s 1) (s 2) (s 3) M S0) as sc end;destruct I as [i j];
 split;[eapply imp_elim;[exact i|apply and_intro;[exact C|apply and_intro;[eapply and_left;exact sc|eapply transitive;[eapply and_left;exact sides|exact L]]]]|
 eapply imp_elim;[exact j|apply and_intro;[exact C|apply and_intro;[eapply and_right;exact sc|eapply transitive;[eapply and_right;exact sides|exact L]]]]].
Defined.
Definition local G p (MT:derives G (model_at (target p))) (MO:derives G (raw (p 6) (p 7) (Succ(p 6))))
 (W:derives G (Le (cap (p 8)) (p 4))) (OW:derives G (Le (p 6) (p 8))) (ONE:derives G (Le one (p 8))):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g h fields ed en et el eg eh test rows smaller O;apply imp_intro.
 match goal with |-derives (?D::?J) _=>pose proof (here J D) as input;set (K:=D::J) end.
 assert (S0:derives K (scope p (s 1) (source k s))) by (eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact input];split;[apply symmetry,under;exact en|split;[apply symmetry,under;exact et|exact tt]]).
 assert (L:derives K (Le (stamp k s) (p 8))) by (eapply left_equality;[apply symmetry,under;exact el|do 2 eapply and_right;exact input]).
 assert (D0:derives K (Le (s 0) (p 8))) by (eapply left_equality;[apply symmetry,under;exact ed|eapply and_left;exact input]).
 assert (B:forall i,derives K (Le (nth i [s 1;source k s] Zero) (p 8))) by (intros i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 6)) Scope [s 1;source k s] i S0)|apply under;exact OW]).
 assert (I0:ArithmeticRankedOccurrenceInduction.mapped K motive k p s) by (destruct k as [[]|[]|[]];try exact tt;destruct smaller as [a b];split;apply under;assumption).
 pose proof (ArithmeticRankedCompactRows.install K (target p) k s (p 8) (under _ _ _ MT) (under _ _ _ W) (under _ _ _ ONE) D0 (B 0) (B 1) L (under _ _ _ test) (children _ _ _ _ I0 (under _ _ _ MO) D0 S0 L)) as res.
 eapply ArithmeticFactTransport.transport;[|exact res];repeat split;first [apply under;assumption|exact tt].
Defined.
Theorem compact G old Z R m V T W U B d n t l g h (M:derives G (model old R m Z)) (E:derives G (fact Z old d n t l g h))
 (MT:derives G (model V U (Succ W) T)) (MO:derives G (raw W U (Succ W))) (F:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t]))
 (P:derives G (Le (cap B) V)) (OW:derives G (Le W B)) (ONE:derives G (Le one B)) (D:derives G (Le d B)) (L:derives G (Le l B)):
 derives G (fact T V d n t l g h).
Proof.
 pose (p:=slots old Z R m V T W U B);eapply imp_elim;[|apply and_intro;[exact D|apply and_intro;[exact F|exact L]]].
 eapply (ArithmeticRankedOccurrenceInduction.run G motive p d n t l g h);[exact M| |exact E].
 intros K f b;eapply local;first [pose proof (b _ MT) as z;rewrite model_rename in z;exact z|pose proof (b _ MO) as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z|
 pose proof (b _ P) as z;unfold cap,query in z;cbn [rename_formula] in z;rewrite ArithmeticCallSyntax.invoke_rename in z;exact z|exact (b _ OW)|exact (b _ ONE)].
Qed.
End ArithmeticRankedCompaction.
Print Assumptions ArithmeticRankedCompaction.compact.
