(** A normal occurrence accepts every smaller cap in its original rank
    table, with every occurrence of the same numerical stamp intact. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankStampConstructors ArithmeticNormalReductionInvariant ArithmeticNormalReductionRules ArithmeticNormalInversion ArithmeticNormalViews ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticRankedNormalCap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation nf:=ArithmeticNormalizedFacts.fact.
Local Abbreviation nm:=ArithmeticNormalizedFacts.model.
Local Abbreviation atom:=ArithmeticNormalizedProgram.AtomicNormal.
Local Abbreviation normal:=ArithmeticNormalReductionInvariant.normal.
Definition slots (W Z R m V S e T b c:term) i:=match i with 0=>W|1=>Z|2=>R|3=>m|4=>V|5=>S|6=>e|7=>T|8=>b|_=>c end.
Definition norm (p:fs):=nm (p 4) (p 5) (p 6) (p 7) (p 8).
Theorem atomic_flag G p d n t l g h (M:derives G (model_at p)) (N:derives G (norm p))
 (E:derives G (entry p d n t l g h)) (A:derives G (nf (p 7) (p 8) atom [n;t])):derives G (Eq h Zero).
Proof.
 eapply (invert G p d n t l g h _ M E);intros K f v k s B ed en et el eg eh T D.
 destruct k as [b|[]|b];try (apply symmetry;exact eh).
 pose proof (v _ N) as nn;unfold norm in nn;rewrite ArithmeticNormalizedFacts.model_rename in nn.
 pose proof (v _ A) as aa;rewrite ArithmeticNormalizedFacts.fact_rename in aa.
 apply false_elim;eapply (ArithmeticNormalInversion.atomic_no_lambda K _ _ _ _ _ (s 1) (s 2) (s 3));[exact nn|].
 eapply ArithmeticFactTransport.transport;[|exact aa];split;[apply symmetry;exact en|split;[apply symmetry;exact et|exact tt]].
Qed.
Definition action (p:fs) d n t l g h:=Imp (And (normal (p 7) (p 8) n t) (Le (p 9) d)) (entry p (p 9) n t l g h).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ltac:(unfold action;apply bounded_imp;[apply bounded_and;[apply bounded_or;apply ArithmeticCheckerFacts.fact_bounded|constructor]|apply ArithmeticCheckerFacts.fact_bounded]))
 (fun p q d n t l g h E=>ltac:(unfold action,entry;repeat rewrite E;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,entry;cbn [rename_formula];rewrite ArithmeticNormalReductionInvariant.normal_rename,fact_rename;reflexivity))
 (fun p d n t l g h f=>ltac:(unfold action,entry,normal,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst,fact_subst;reflexivity)).
Definition put (c:term) (s:fs) i:=match i with 0=>c|_=>s i end.
Definition rebuild G p k s (M:derives G (model_at p)) (N:derives G (norm p)) (A:derives G (normal (p 7) (p 8) (s 1) (source k s)))
 (C:derives G (Le (p 9) (s 0))) (B:forall i,i<arity k->derives G (Le (s i) (p 0))) (E:derives G (entry p (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k)))
 (T:derives G (constraints k s)) (D:data G k p s) (I:ArithmeticRankedOccurrenceInduction.mapped G motive k p s):
 derives G (entry p (p 9) (s 1) (source k s) (stamp k s) (grade k s) (flag k)).
Proof.
 assert (fields:forall i,i<arity k->derives G (Le (put (p 9) s i) (p 0))) by (intros [|i] b;[eapply transitive;[exact C|exact (B 0 b)]|exact (B (S i) b)]).
 assert (head:derives G (Le (query (p 9) (s 1) (source k s) (stamp k s) (grade k s) (flag k)) (p 0))).
 { eapply transitive;[|apply reflects;eapply and_left;exact E]. unfold query,invoke;cbn [tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[exact C|apply reflexive]]. }
 destruct k as [v|lam|red].
 - destruct v;exact (ArithmeticRankStampConstructors.install G _ p (put (p 9) s) M fields head T D).
 - pose proof (ArithmeticNormalReductionRules.first G (node (Binder lam)) _ _ _ _ _ _ _ _ N A) as n0;pose proof (ArithmeticNormalReductionRules.second G (node (Binder lam)) _ _ _ _ _ _ _ _ N A) as n1.
   destruct I as [i j];destruct lam;eapply (ArithmeticRankStampConstructors.install G _ p (put (p 9) s) M fields head T);split;first [eapply imp_elim;[exact i|apply and_intro;assumption]|eapply imp_elim;[exact j|apply and_intro;assumption]].
 - destruct red.
   + destruct D as [L R];pose proof (and_left _ _ _ (ArithmeticNormalReductionRules.children G AppNode _ _ _ _ _ _ _ _ N A)) as a.
     apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply atomic_flag;[exact M|exact N|exact L|exact a]].
   + pose proof (ArithmeticNormalReductionRules.first G AppNode _ _ _ _ _ _ _ _ N A) as n0;pose proof (ArithmeticNormalReductionRules.second G AppNode _ _ _ _ _ _ _ _ N A) as n1.
     destruct I as [i j];eapply (ArithmeticRankStampConstructors.install G _ p (put (p 9) s) M fields head T);split;[eapply imp_elim;[exact i|apply and_intro;assumption]|eapply imp_elim;[exact j|apply and_intro;assumption]].
Defined.
Definition local G p (M:derives G (model_at p)) (N:derives G (norm p)):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g h B ed en et el eg eh T D I O;apply imp_intro.
 match goal with |-derives (?L::?J) _=>set (K:=L::J);pose proof (here J L) as pair end.
 assert (v:derives K (normal (p 7) (p 8) (s 1) (source k s))) by (eapply ArithmeticNormalReductionInvariant.move;[apply symmetry,under;exact en|apply symmetry,under;exact et|eapply and_left;exact pair]).
 assert (c:derives K (Le (p 9) (s 0))) by (eapply right_equality;[apply symmetry,under;exact ed|eapply and_right;exact pair]).
 assert (occ:derives K (entry p (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k))) by (eapply ArithmeticFactTransport.transport;[|apply under;exact O];repeat split;first [apply symmetry,under;assumption|exact tt]).
 assert (dl:data K k p s) by (destruct k as [[]|[]|[]];try (apply under;exact D);destruct D as [x y];split;apply under;assumption).
 assert (il:ArithmeticRankedOccurrenceInduction.mapped K motive k p s) by (destruct k as [[]|[]|[]];try exact tt;destruct I as [x y];split;apply under;assumption).
 pose proof (rebuild K p k s (under _ _ _ M) (under _ _ _ N) v c (fun i e=>under _ _ _ (B i e)) occ (under _ _ _ T) dl il) as res.
 eapply ArithmeticFactTransport.transport;[|exact res];split;[apply eq_reflexivity|repeat split;first [apply under;assumption|exact tt]].
Defined.
Theorem lower G W Z R m V S e T b c d n t l g h (M:derives G (model W R m Z)) (N:derives G (nm V S e T b))
 (E:derives G (fact Z W d n t l g h)) (A:derives G (normal T b n t)) (C:derives G (Le c d)):derives G (fact Z W c n t l g h).
Proof.
 set (p:=slots W Z R m V S e T b c);eapply imp_elim;[|apply and_intro;[exact A|exact C]].
 eapply (ArithmeticRankedOccurrenceInduction.run G motive p d n t l g h);[exact M| |exact E].
 intros K f v;eapply local;[exact (ArithmeticRankedOccurrenceInduction.lift_model G p K f v M)|pose proof (v _ N) as q;rewrite ArithmeticNormalizedFacts.model_rename in q;exact q].
Qed.
End ArithmeticRankedNormalCap.
Print Assumptions ArithmeticRankedNormalCap.atomic_flag.
Print Assumptions ArithmeticRankedNormalCap.lower.
