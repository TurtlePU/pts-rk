(** Offset addresses and imported original rows may live at different widths.
    Compare physical rows without bounding the larger table by the small one. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticRelativeModelCarrier
 ArithmeticPositiveMonotonicity ArithmeticSuccessorDeductions ArithmeticOffsetScopedFunctionality
 ArithmeticSelectedStampPrefixSupply ArithmeticTypingOffsetOperations ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw B R:=(model B R(Succ B)).
Local Abbreviation graph V B R T:=(ArithmeticOffsetShiftProgram.model V R(Succ B)T(Succ V)).
Local Abbreviation edge V T:= (ArithmeticOffsetShiftProgram.fact T(Succ V)).
Local Abbreviation rn:=rename_term.
Theorem copy G W R V T Q S X L k d t u
 (old:derives G(raw W R))(src:derives G(graph V W R T))(dst:derives G(raw Q S))(out:derives G(graph X Q S L))
 (w:derives G(Le W Q))(v:derives G(Le V X))(r:derives G(edge V T k d t u)):derives G(edge X L k d t u).
Proof.
 pose proof (ArithmeticRelativeModelCarrier.included_models G ArithmeticOffsetShiftProgram.program V X R (Succ W) S (Succ Q) T L
   v (ArithmeticSuccessorDeductions.successor_monotone _ _ _ w)(ArithmeticModelCarrier.original_included _ _ _ _ _ w old dst)src out) as inc.
 apply and_intro;[eapply transitive;[exact(and_left _ _ _ r)|apply ArithmeticSuccessorDeductions.successor_monotone;exact v]|
  eapply ArithmeticPositiveMonotonicity.use_included;[exact inc|exact(and_left _ _ _ r)|exact(and_right _ _ _ r)]].
Qed.
Local Ltac summand:=first[apply reflexive|
 lazymatch goal with |-derives ?G(Le ?a(Add ?b ?c))=>first
 [refine(transitive G a b _ _ (ArithmeticAdditionCancellation.extend_right G b c));summand|
  refine(transitive G a c _ _ (ArithmeticDigitBounds.extend_left G b c));summand] end].
Theorem agree G B A W R V T Q S X L n k d t u v
 (base:derives G(raw B A))(old:derives G(raw W R))(src:derives G(graph V W R T))
 (dst:derives G(raw Q S))(out:derives G(graph X Q S L))
 (depth:derives G(Le k n))(scope:derives G(fact A(Succ B)Scope[n;t]))
 (left:derives G(edge V T k d t u))(right:derives G(edge X L k d t v)):derives G(Eq u v).
Proof.
 eapply (ArithmeticSelectedStampPrefixSupply.offset G (Add B(Add(Add W V)(Add Q X))) d);intros J f F mv total amount ok.
 pose(P:=ArithmeticTypingOffsetParameters.substitutions F).
 pose(ready:=ArithmeticTypingOffsetModels.substitution_conditions J F ok).
 pose(big:=ArithmeticTypingOffsetOperations.offset_original J F ok).
 pose(aux:=ArithmeticTypingOffsetOperations.offset_model J F ok).
 pose(cap:=ArithmeticTypingOffsetModels.source_input_bound J F ok).
 pose(up:=ArithmeticOffsetSubstitutionCarrier.source_to_offset J P ready).
 pose proof(mv _ base)as mb;rewrite model_rename in mb.
 pose proof(mv _ old)as mo;rewrite model_rename in mo.
 pose proof(mv _ dst)as md;rewrite model_rename in md.
 pose proof(mv _ src)as ms;rewrite ArithmeticOffsetShiftProgram.model_rename in ms.
 pose proof(mv _ out)as mt;rewrite ArithmeticOffsetShiftProgram.model_rename in mt.
 pose proof(mv _ scope)as sc;rewrite fact_rename in sc.
 pose proof(mv _ left)as l;rewrite ArithmeticOffsetShiftProgram.fact_rename in l.
 pose proof(mv _ right)as r;rewrite ArithmeticOffsetShiftProgram.fact_rename in r.
 eapply (ArithmeticOffsetScopedFunctionality.unique J P(rn f n)(rn f k)(rn f d)(rn f t));[exact ready|
   rewrite <-amount;exact(ArithmeticTypingOffsetModels.amount_input_bound _ _ ok)|exact(mv _ depth)| | |].
 - eapply ArithmeticModelCarrier.original_fact;[|exact mb|exact(ArithmeticOffsetSubstitutionSetup.source_model _ _ ready)|exact sc].
   eapply transitive;[|exact cap];rewrite total;cbn [rename_term];summand.
 - eapply copy;[exact mo|exact ms|exact big|exact aux| | |exact l].
   all: eapply transitive;[|exact up];eapply transitive;[|exact cap];rewrite total;cbn [rename_term];summand.
 - eapply copy;[exact md|exact mt|exact big|exact aux| | |exact r].
   all: eapply transitive;[|exact up];eapply transitive;[|exact cap];rewrite total;cbn [rename_term];summand.
Qed.
Print Assumptions agree.
