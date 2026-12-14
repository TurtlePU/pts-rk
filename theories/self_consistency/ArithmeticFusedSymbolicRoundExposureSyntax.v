(** Bounded state for following a physical greedy history until it first
    exposes a product. The time left is charged against the original path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHeadPathProgram ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticContextInsertionSyntax ArithmeticParallelPassObservation ArithmeticRankedOccurrenceInduction ArithmeticRankedHistoryDescent ArithmeticSourceModelWitnesses ArithmeticDiscreteOrder ArithmeticCallBounds.
Module ArithmeticFusedSymbolicRoundExposureSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Abbreviation digit:=ArithmeticRankedHistoryDescent.digit.
Definition fields (won:bool)(p:nat->term)i n t j a b:=if won
 then And (Le j (p 4))(And (Le (p 4)(Add(p 8)j))(digit p j(pi a b)))
 else And (Le j i)(And (Le (Add(p 4)j)(Add(p 8)i))(hp (p 6)(p 7)n t j(pi a b))).
Definition packet won (p:nat->term)i n t:=exists_block 3 (p 6)(fields won (fun j=>up 3 (p j))(up 3 i)(up 3 n)(up 3 t)(Var 2)(Var 1)(Var 0)).
Definition won p:=packet true p Zero Zero Zero.
Definition choice p i n t:=Or (won p)(packet false p i n t).
Lemma fields_ren w p i n t j a b f:rename_formula f(fields w p i n t j a b)=fields w (ren f p)(rn f i)(rn f n)(rn f t)(rn f j)(rn f a)(rn f b).
Proof. destruct w;unfold fields,digit;cbn [rename_formula];rewrite ?ArithmeticBoundedDigitSubstitution.bounded_digit_rename,?ArithmeticHeadPathProgram.fact_rename,binary_rename;reflexivity. Qed.
Lemma fields_sub w p i n t j a b f:subst_formula f(fields w p i n t j a b)=fields w (sub f p)(subst_term f i)(subst_term f n)(subst_term f t)(subst_term f j)(subst_term f a)(subst_term f b).
Proof. destruct w;unfold fields,digit;cbn [subst_formula];rewrite ?ArithmeticBoundedDigitSubstitution.bounded_digit_subst,?ArithmeticHeadPathProgram.fact_subst,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma fields_ext w p q i n t j a b (eq:forall z,p z=q z):fields w p i n t j a b=fields w q i n t j a b.
Proof. destruct w;unfold fields,digit;repeat rewrite eq;reflexivity. Qed.
Lemma packet_ren w p i n t f:rename_formula f(packet w p i n t)=packet w (ren f p)(rn f i)(rn f n)(rn f t).
Proof. unfold packet;rewrite ArithmeticBoundedClauseSyntax.block_rename,fields_ren,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;eapply fields_ext;intro j;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma packet_sub w p i n t f:subst_formula f(packet w p i n t)=packet w (sub f p)(subst_term f i)(subst_term f n)(subst_term f t).
Proof. unfold packet;rewrite ArithmeticGroundHornSyntax.block_subst,fields_sub,!ArithmeticGroundHornSyntax.lifted_up;f_equal;eapply fields_ext;intro j;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma packet_ext w p q i n t (eq:forall z,p z=q z):packet w p i n t=packet w q i n t.
Proof. unfold packet;rewrite (eq 6);f_equal;apply fields_ext;intro z;rewrite eq;reflexivity. Qed.
Lemma packet_bounded w p i n t:bounded (packet w p i n t).
Proof. unfold packet;apply exists_bounded;destruct w;unfold fields,digit;repeat first [apply ArithmeticHeadPathProgram.fact_bounded|apply ArithmeticBoundedDigits.digit_bounded|constructor]. Qed.
Definition motive:ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine (ArithmeticRankedOccurrenceInduction.Motive (fun p i n t _ _ _=>choice p i n t) _ _ _ _).
 - intros;apply bounded_or;apply packet_bounded.
 - intros p q i n t a b c e;unfold choice,won;rewrite !(packet_ext _ p q _ _ _ e);reflexivity.
 - intros;unfold choice,won;cbn [rename_formula];rewrite !packet_ren;reflexivity.
 - intros;unfold choice,won;cbn [subst_formula];rewrite !packet_sub;reflexivity.
Defined.
Definition pack G w p i n t j a b (bj:derives G (Le j(p 6)))(ba:derives G (Le a(p 6)))(bb:derives G (Le b(p 6)))(v:derives G (fields w p i n t j a b)):derives G (packet w p i n t).
Proof.
 unfold packet;eapply (ArithmeticWitnessAssignments.witnesses G 3 _ _ (fun k=>nth k [b;a;j]Zero));[intros [|[|[|k]]] z;try lia;assumption|].
 rewrite fields_sub,!ArithmeticLocalAssignments.assign_up;destruct w;unfold fields,digit,sub;rewrite !ArithmeticLocalAssignments.assign_up;exact v.
Defined.
Definition use G w p i n t Z (e:derives G (packet w p i n t))
 (go:forall J f,ext G J f->forall j a b,derives J (fields w (ren f p)(rn f i)(rn f n)(rn f t)j a b)->derives J (rename_formula f Z)):derives G Z.
Proof. eapply eliminate;[|exact e];unfold ArithmeticQuantifierBlocks.raise;eapply (go _ _ (ArithmeticSourceModelWitnesses.under_block 3 G (p 6)_) (Var 2)(Var 1)(Var 0));apply here. Defined.
Definition path_fields G C H n t k a b (path:derives G (hp C H n t k(pi a b))):(derives G (Le k C)*derives G (Le a C)*derives G (Le b C))%type.
Proof.
 pose (cap:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3 path));split;[split|].
 - exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 path)).
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact cap].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact cap].
Defined.
Definition live G p i n t k a b (clock:derives G (Le k i))(fund:derives G (Le (Add(p 4)k)(Add(p 8)i)))(path:derives G (hp(p 6)(p 7)n t k(pi a b))):derives G (packet false p i n t).
Proof. destruct (path_fields _ _ _ _ _ _ _ _ path) as [[bk ba] bb];exact (pack G false p i n t k a b bk ba bb (and_intro _ _ _ clock (and_intro _ _ _ fund path))). Defined.
End ArithmeticFusedSymbolicRoundExposureSyntax.
Print Assumptions ArithmeticFusedSymbolicRoundExposureSyntax.motive.
