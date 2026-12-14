(** Every accepted rank stamp has a hereditary ceiling at its initial
    observer size. Only the resulting label ceiling is carried to later rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticFactTransport ArithmeticStructuralCallBounds ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedLabelCeiling ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticRankedLabelInitialization.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Definition cap B:=ArithmeticRankedLabelCeiling.query B B B.
Definition slots (V Z R m W T B:term) (i:nat):=match i with 0=>V|1=>Z|2=>R|3=>m|4=>W|5=>T|_=>B end.
Definition put (p s:fs) i:=match i with 0=>p 6|_=>s i end.
Definition action (p:fs) (d n t l g h:term):=ArithmeticRankedLabelCeiling.actual (p 5) (p 4) (p 6) t l.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(apply ArithmeticCheckerFacts.fact_bounded))
 (fun p q d n t l g h E=>ltac:(unfold action;repeat rewrite E;reflexivity))
 (fun p d n t l g h f=>ltac:(apply ArithmeticRankedLabelCeiling.actual_rename))
 (fun p d n t l g h f=>ltac:(apply ArithmeticRankedLabelCeiling.actual_subst)).
Definition local G p (M:derives G (ArithmeticRankedLabelCeiling.model (p 4) (p 5)))
 (V:derives G (Le (p 0) (p 6))) (W:derives G (Le (cap (p 6)) (p 4))):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g h fields ed en et el eg eh test rows smaller O.
 assert (old:forall i,derives G (Le (nth i [d;n;t;l;g;h] Zero) (p 6))) by (intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 0)) Context [d;n;t;l;g;h] i O)|exact V]).
 assert (b:derives G (Le (p 6) (p 4))) by (eapply transitive;[exact (ArithmeticCallBounds.call_field G Context [p 6;p 6;p 6] 0)|exact W]).
 assert (loc:forall i,i<ArithmeticRankedLabelCeiling.arity k->derives G (Le (put p s i) (p 4))).
 { intros [|i] j;[exact b|eapply transitive;[|exact b];eapply transitive;[apply fields|exact V];destruct k as [[]|[]|[]];cbn in *;lia]. }
 assert (price:derives G (Le (ArithmeticRankedLabelCeiling.head_code k (put p s)) (p 4))).
 { eapply transitive;[|exact W];unfold ArithmeticRankedLabelCeiling.head_code,cap,ArithmeticRankedLabelCeiling.query,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|eapply left_equality;[apply symmetry;exact et|exact (old 2)]|eapply left_equality;[apply symmetry;exact el|exact (old 3)]]. }
 assert (guards:derives G (ArithmeticRankedLabelCeiling.constraints k (put p s))).
 { apply and_intro;[eapply left_equality;[apply symmetry;exact eg|exact (old 4)]|apply and_intro;[|apply eq_reflexivity]];destruct k as [[]|[]|[]];try apply zero. all:eapply transitive;[apply (fields 10);cbn;lia|exact V]. }
 assert (sub:ArithmeticRankedLabelCeiling.data G (p 4) (p 5) k (put p s)) by (destruct k as [[]|[]|[]];exact smaller).
 pose proof (ArithmeticRankedLabelCeiling.install G (p 4) (p 5) k (put p s) M loc price guards sub) as v.
 eapply ArithmeticFactTransport.transport;[|exact v];split;[apply eq_reflexivity|split;[exact et|split;[exact el|exact tt]]].
Defined.
Theorem initialize G V Z R m W T B d n t l g h (M:derives G (model V R m Z))
 (F:derives G (fact Z V d n t l g h)) (N:derives G (ArithmeticRankedLabelCeiling.model W T)) (v:derives G (Le V B)) (w:derives G (Le (cap B) W)):
 derives G (ArithmeticRankedLabelCeiling.actual T W B t l).
Proof. eapply (ArithmeticRankedOccurrenceInduction.run G motive (slots V Z R m W T B) d n t l g h);[exact M| |exact F].
 intros K f b;eapply local;[pose proof (b _ N) as z;rewrite ArithmeticRankedLabelCeiling.model_rename in z;exact z|exact (b _ v)|pose proof (b _ w) as z;unfold cap,ArithmeticRankedLabelCeiling.query in z;cbn [rename_formula] in z;rewrite ArithmeticCallSyntax.invoke_rename in z;exact z]. Qed.
End ArithmeticRankedLabelInitialization.
Print Assumptions ArithmeticRankedLabelInitialization.initialize.
