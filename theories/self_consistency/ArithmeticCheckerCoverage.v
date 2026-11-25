(** Exact coverage of arbitrary accepted original binary full-source proofs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes NativeProofCodes
 ExplicitRuleCodes ExplicitProofChecker ExplicitSourceRoundtrip ExplicitBinaryProofs ProofBinaryCodec
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerProgram
 ArithmeticCheckerRules ArithmeticCheckerMeaning ArithmeticCheckerRuleSoundness ArithmeticCheckerCoverageBase
 ArithmeticCheckerScopeCoverage ArithmeticCheckerRuleCoverage ArithmeticCheckerSoundness.
Import ListNotations.
Module ArithmeticCheckerCoverage.
Import NativeProofCodes.NativeProofCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerMeaning.ArithmeticCheckerMeaning
 ArithmeticCheckerRuleSoundness.ArithmeticCheckerRuleSoundness ArithmeticCheckerCoverageBase.ArithmeticCheckerCoverageBase
 ArithmeticCheckerScopeCoverage.ArithmeticCheckerScopeCoverage ArithmeticCheckerRuleCoverage.ArithmeticCheckerRuleCoverage
 ArithmeticCheckerSoundness.ArithmeticCheckerSoundness ContextLookupCodes.ContextLookupCodes
 ExplicitRuleCodes.ExplicitRuleCodes ExplicitProofChecker.ExplicitProofChecker.

Lemma children_coverage qs cs:
 Forall2(fun j c=>computes Tree[enc c;enc(encode_judgment j)])qs cs->
 computes Children[enc(encode_list cs);enc(encode_list(map encode_judgment qs))].
Proof.
 intro H;induction H as[|j c js cs HT HL IH].
 - execute children_nil (@nil nat).
 - execute children_cons [enc c;enc(encode_list cs);enc(encode_judgment j);enc(encode_list(map encode_judgment js))];
   try(values;cbn [encode_list map];rewrite !enc_pair;reflexivity).
   values;apply derived_cons;[exact HT|apply derived_cons;[exact IH|constructor]].
Qed.
Lemma node_coverage r cs:
 computes Children[enc(encode_list cs);enc(encode_list(map encode_judgment(premises r)))]->
 computes Tree[enc(node r cs);enc(encode_judgment(conclusion r))].
Proof.
 intro HC;execute tree_node [enc(encode_judgment(conclusion r));enc(encode_instance r);
  enc(encode_list cs);enc(encode_list(map encode_judgment(premises r)))];
  try(values;unfold node;rewrite !enc_pair;reflexivity).
 values;apply derived_cons;[apply rule_coverage|apply derived_cons;[exact HC|constructor]].
Qed.
Theorem tree_coverage fuel:forall c,check_tree fuel c=true->computes Tree[enc c;enc(claim c)].
Proof.
 induction fuel;intros[tag|j[tag|r ps]]H;try discriminate.
 cbn [check_tree]in H;destruct(decode_instance r)as[ri|]eqn:ER;[|discriminate].
 destruct(decode_list ps)as[cs|]eqn:EP;[|discriminate].
 apply andb_true_iff in H as[E HC];apply code_eqb_true in E;subst j.
 rewrite <-(ExplicitSourceRoundtrip.instance_decode_encode _ _ ER),
   <-(ExplicitSourceRoundtrip.list_decode_encode _ _ EP).
 change(computes Tree[enc(node ri cs);enc(encode_judgment(conclusion ri))]);apply node_coverage,children_coverage.
 clear EP;apply children_spec in HC;induction HC as[|q p qs cs[EQ HP]HL IH];[constructor|].
 constructor;[rewrite <-EQ;apply IHfuel,HP|exact IH].
Qed.
Theorem proof_query_coverage p:ExplicitBinaryProofs.proof_check p=true->computes ProofQuery[p].
Proof.
 unfold ExplicitBinaryProofs.proof_check;destruct(ProofBinaryCodec.decode p)as[c|]eqn:EP;[|discriminate];intro HC.
 rewrite <-(ProofBinaryCodec.decode_exact _ _ EP).
 execute proof_query [ProofBinaryCodec.encode c;enc c;enc(claim c);length(ProofBinaryCodec.binary c)].
 values;apply derived_cons;[apply binary_coverage|apply derived_cons;[eapply tree_coverage;exact HC|constructor]].
Qed.
Lemma bottom_root_coverage c(t:Term nat 0):check c=true->
 claim c=encode_judgment(TypingJudgment ε t Bottom)->computes BottomQuery[ProofBinaryCodec.encode c].
Proof.
 intros HC HJ;execute bottom_query [ProofBinaryCodec.encode c;enc c;enc(encode_term t);length(ProofBinaryCodec.binary c)].
 values;apply derived_cons;[apply binary_coverage|apply derived_cons;[|constructor]].
 change(computes Tree[enc c;enc(encode_judgment(TypingJudgment ε t Bottom))]).
 rewrite <-HJ;eapply tree_coverage;exact HC.
Qed.
Theorem bottom_query_coverage p:ExplicitBinaryProofs.proof_of_bottom p=true->computes BottomQuery[p].
Proof.
 unfold ExplicitBinaryProofs.proof_of_bottom;destruct(ProofBinaryCodec.decode p)as[c|]eqn:EP;[|discriminate].
 unfold accepts_bottom;rewrite andb_true_iff;intros[HC HB].
 destruct(check_sound c HC)as[j[E HJ]];unfold bottom_claim in HB;rewrite <-E,judgment_roundtrip in HB.
 destruct j as[n G|n G t A|n G t u A];try discriminate;destruct n;[|discriminate].
 dependent elimination G;apply term_eqb_correct in HB;subst A.
 rewrite <-(ProofBinaryCodec.decode_exact _ _ EP);apply(bottom_root_coverage c t);[exact HC|symmetry;exact E].
Qed.
Theorem proof_query_exact p:computes ProofQuery[p]<->ExplicitBinaryProofs.proof_check p=true.
Proof. split;[apply opcode_sound|apply proof_query_coverage]. Qed.
Theorem bottom_query_exact p:computes BottomQuery[p]<->ExplicitBinaryProofs.proof_of_bottom p=true.
Proof. split;[apply opcode_sound|apply bottom_query_coverage]. Qed.
End ArithmeticCheckerCoverage.
Print Assumptions ArithmeticCheckerCoverage.tree_coverage.
Print Assumptions ArithmeticCheckerCoverage.proof_query_exact.
Print Assumptions ArithmeticCheckerCoverage.bottom_query_exact.
