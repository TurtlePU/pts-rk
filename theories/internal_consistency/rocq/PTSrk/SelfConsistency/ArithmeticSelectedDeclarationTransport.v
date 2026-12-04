(** The grade recorded at the original lookup holds at the current variable;
    an intervening normalized declaration extends the same bounded prefix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourceTransfer ArithmeticRankStampPrefixGrade ArithmeticRankStampRequest ArithmeticRankStampTransport ArithmeticRankStampNodes
 ArithmeticSelectedDeclarations ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypedOffsetPrefix ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup
 ArithmeticTypingOffsetInsertion ArithmeticBinaryConstructors ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticSelectedDeclarationTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticRankStampRequest.ArithmeticRankStampRequest ArithmeticSelectedDeclarations.ArithmeticSelectedDeclarations
 ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation limit_input F:=(ArithmeticOffsetSubstitutionSetup.source_bound (O.substitutions F)).
Local Abbreviation seed F:=(ArithmeticOffsetContextData.seed (O.contexts F)).
Definition source F:=HereditaryNormalParameters (O.src_bound F) (O.src_bound F) Zero Zero (O.src_original F) (O.src_aux F) Zero Zero.
Definition frame F P:=And (ArithmeticTypingOffsetSetup.conditions F) (And (ArithmeticTypedSourceTransfer.includes P (source F)) (Le (normal_bound P) (O.amount F))).
Lemma frame_ren F P f:rename_formula f (frame F P)=frame (O.rename_parameters f F) (rename_parameters f P).
Proof. unfold frame;cbn [rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticTypedSourceTransfer.includes_rename;reflexivity. Qed.
Definition enough G F P E (M:derives G (frame F P)) (H:derives G (Le E (normal_bound P))):derives G (Le E (seed F)).
Proof. eapply transitive;[exact H|];eapply transitive;[do 3 eapply and_right;eapply and_left;eapply and_right;exact M|].
 eapply transitive;[eapply ArithmeticTypingOffsetModels.source_scope_bound;eapply and_left;exact M|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Ltac component H:=first [exact H|let a:=fresh in pose proof (and_left _ _ _ H) as a;exact a|
 let b:=fresh in pose proof (and_right _ _ _ H) as b;component b].
Definition observe G F P n E k v c T g A B b j z r (M:derives G (frame F P))
 (D:derives G (tracks F n E k v)) (TY:derives G (typing P n E (unary TVar c) T)) (N:derives G (number P c k))
 (Q:derives G (request P n E T g A B b j z r)):derives G (Eq g v).
Proof.
 eapply expose;[exact D|]. intros J f m s h.
 pose proof (m _ M) as mm;rewrite frame_ren in mm;pose (Y:=rename_parameters f P);pose (U:=O.rename_parameters f F).
 pose proof (m _ TY) as ty;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in ty.
 pose proof (m _ Q) as rq;rewrite request_rename in rq;pose proof (m _ N) as nn;rewrite number_rename in nn.
 pose proof (and_left _ _ _ h) as e;pose proof (and_left _ _ _ (and_right _ _ _ h)) as i.
 assert (vy:derives J (typing Y (Add (s 0) (s 2)) (rn f E) (unary TVar (rn f c)) (rn f T))) by
 (eapply ArithmeticFactTransport.transport;[|exact ty];repeat split;first [apply symmetry;exact e|apply eq_reflexivity|exact tt]).
 cbn [rename_formula];eapply (ArithmeticRankStampPrefixGrade.through _ U Y (s 0) (s 1) (s 2) (rn f E) (s 4) (s 5) (rn f v) (s 3));
 [component mm|eapply and_left;eapply and_left;eapply and_right;exact mm| | |component h|component h|component h|component h|exact vy| |].
 - eapply transitive;[eapply right_equality;[exact e|apply ArithmeticDigitBounds.extend_left]|].
   eapply transitive;[exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 ty)|component mm].
 - eapply enough;[exact mm|exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 ty)].
 - eapply ArithmeticFactTransport.transport;[|exact nn];split;[apply eq_reflexivity|split;[apply symmetry;exact i|exact tt]].
 - eapply ArithmeticRankStampTransport.at_request;[apply symmetry;exact e|apply eq_reflexivity|apply eq_reflexivity|exact rq].
Qed.
Definition advance (s:nat->term) (i:nat):=match i with 2=>Succ (s 2)|_=>s i end.
Theorem extend G F P n E k v U a j y T (M:derives G (frame F P)) (D:derives G (tracks F n E k v))
 (N:derives G (normal P n U)) (S0:derives G (sorted P n E U a j))
 (C:derives G (typing P (Succ n) (binary GExtend E U) y T)):
 derives G (tracks F (Succ n) (binary GExtend E U) (Succ k) v).
Proof.
 eapply expose;[exact D|];intros J f m s h;rewrite tracks_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (m _ M) as mm;rewrite frame_ren in mm;pose (Y:=rename_parameters f P);pose (V:=O.rename_parameters f F).
 pose proof (and_left _ _ _ mm) as ofr;pose proof (and_left _ _ _ (and_right _ _ _ mm)) as inc.
 pose proof (m _ S0) as so;rewrite sorted_rename in so;pose proof (m _ N) as no;rewrite normal_rename in no.
 pose proof (m _ C) as ch;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in ch.
 pose (n0:=Add (s 0) (s 2));pose proof (and_left _ _ _ h) as en;pose proof (and_left _ _ _ (and_right _ _ _ h)) as ek.
 assert (dd:derives J (Le (Succ (s 2)) (O.amount V))).
 { eapply transitive;[eapply ArithmeticSuccessorDeductions.successor_monotone;eapply right_equality;[exact en|apply ArithmeticDigitBounds.extend_left]|].
   eapply transitive;[exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 ch)|component mm]. }
 assert (ty:derives J (typing (source V) n0 (rn f E) (rn f U) (unary TSort (rn f a)))).
 { eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ Y (source V) ArithmeticNormalizedProgram.Typing _ inc (and_left _ _ _ so))].
   repeat split;first [apply symmetry;exact en|apply eq_reflexivity|exact tt]. }
 assert (nt:derives J (normal (source V) n0 (rn f U))).
 { eapply ArithmeticFactTransport.transport;[|exact (ArithmeticTypedSourceTransfer.auxiliary _ Y (source V) ArithmeticNormalizedProgram.Normal _ inc no)].
   repeat split;first [apply symmetry;exact en|apply eq_reflexivity|exact tt]. }
 eapply (close _ V _ _ _ _ (advance s));[exact dd|].
 apply and_intro;[eapply transitivity;[apply arithmetic,addition_successor|apply successor;exact en]|apply and_intro].
 - eapply transitivity;[apply arithmetic,addition_successor|apply successor;exact ek].
 - apply and_intro;[|do 3 eapply and_right;exact h].
   eapply (ArithmeticTypedOffsetPrefix.extension _ V (s 0) (s 1) (s 2) (rn f E) (rn f U) (rn f a) (rn f j) (O.scope_bound V) (O.scope_table V));
    [exact ofr|eapply transitive;[exact dd|eapply ArithmeticTypingOffsetModels.amount_input_bound;exact ofr]| |component h|
     eapply ArithmeticTypingOffsetModels.scope_original;exact ofr|eapply ArithmeticTypingOffsetModels.scope_context_bound;exact ofr|
     eapply ArithmeticTypingOffsetCarrier.typed_subject;[exact ofr|exact ty]|
     eapply (ArithmeticTypingOffsetInsertion.auxiliary_fact _ V ArithmeticNormalizedProgram.Typing);[exact ofr|exact ty]|
     eapply (ArithmeticTypingOffsetInsertion.auxiliary_fact _ V ArithmeticNormalizedProgram.Normal);[exact ofr|exact nt]| |].
   + eapply (ArithmeticTypingOffsetCarrier.typed_context _ V (s 0) (s 1) (s 4) (unary TSort (s 5)));[exact ofr|component h].
   + eapply (ArithmeticTypingOffsetModels.old_fact _ V Natural);[exact ofr|
     exact (ArithmeticTypedSourceTransfer.numeric _ Y (source V) Natural _ inc (and_right _ _ _ so))].
   + eapply enough;[exact mm|exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 ch)].
Qed.
End ArithmeticSelectedDeclarationTransport.
Print Assumptions ArithmeticSelectedDeclarationTransport.observe.
Print Assumptions ArithmeticSelectedDeclarationTransport.extend.
