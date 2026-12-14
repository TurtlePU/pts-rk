(** Soundness of tree assembly, the original binary codec, and root queries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes NativeProofCodes
 ExplicitRuleCodes ExplicitProofChecker ExplicitBinaryProofs ProofBinaryCodec
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerMeaning
 ArithmeticCheckerLeaves ArithmeticCheckerTransforms ArithmeticCheckerRuleSoundness.
Import ListNotations.
Module ArithmeticCheckerStructure.
Import NativeProofCodes.NativeProofCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ContextLookupCodes.ContextLookupCodes ExplicitRuleCodes.ExplicitRuleCodes
 ExplicitProofChecker.ExplicitProofChecker ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerMeaning.ArithmeticCheckerMeaning ArithmeticCheckerLeaves.ArithmeticCheckerLeaves
 ArithmeticCheckerTransforms.ArithmeticCheckerTransforms ArithmeticCheckerRuleSoundness.ArithmeticCheckerRuleSoundness.

Lemma list_injective xs ys:encode_list xs=encode_list ys->xs=ys.
Proof. intro E;pose proof(list_roundtrip xs);rewrite E,list_roundtrip in H;congruence. Qed.
Lemma judgment_list_injective xs:forall ys,map encode_judgment xs=map encode_judgment ys->xs=ys.
Proof.
 induction xs as[|x xs IH];intros[|y ys]E;cbn [map] in E;try discriminate;[reflexivity|].
 injection E as EJ ES;apply judgment_injective in EJ;subst y;f_equal;auto.
Qed.
Theorem children_nil_valid:clause_valid children_nil.
Proof. unfold children_nil;start;exists[],[];split;[reflexivity|split;[reflexivity|constructor]]. Qed.
Theorem children_cons_valid:clause_valid children_cons.
Proof.
 unfold children_cons;start;unpack.
 match goal with H:quotes ?q ?c,K:Forall2 quotes ?qs ?cs|-_=>exists(q::qs),(c::cs)end.
 split;[cbn [encode_list];rewrite enc_pair;codes_equal|].
 split;[cbn [encode_list map];rewrite enc_pair;codes_equal|constructor;assumption].
Qed.
Theorem tree_node_valid:clause_valid tree_node.
Proof.
 unfold tree_node;start;unpack.
 match goal with H:enc(encode_list(map encode_judgment(premises ?r))) = ?x,
 K:enc(encode_list(map encode_judgment ?qs)) = ?x|-_=>
 assert(E:premises r=qs)by(apply judgment_list_injective,list_injective,ArithmeticTreeCodes.encode_injective;change(enc(encode_list(map encode_judgment(premises r)))=enc(encode_list(map encode_judgment qs)));congruence);subst qs end.
 match goal with H:Forall2 quotes(premises ?r)?cs|-_=>exists(conclusion r),(node r cs)end.
 split;[unfold node;rewrite !enc_pair;codes_equal|split;[assumption|apply node_complete;assumption]].
Qed.
Lemma encoded_atom tag:ProofBinaryCodec.encode(StructuralCodes.Atom tag)=64+2*tag_number tag.
Proof. destruct tag;reflexivity. Qed.
Lemma binary_atom_length tag:length(ProofBinaryCodec.binary(StructuralCodes.Atom tag))=6.
Proof. destruct tag;reflexivity. Qed.
Theorem binary_atom_valid tag:clause_valid(binary_atom tag).
Proof.
 unfold binary_atom;start;rewrite !numeral_value;exists(StructuralCodes.Atom tag);split;[reflexivity|].
 split;[apply encoded_atom|apply binary_atom_length].
Qed.
Theorem binary_pair_valid:clause_valid binary_pair.
Proof.
 unfold binary_pair;start;unpack.
 match goal with H:enc ?a = v 0,K:enc ?b = v 1|-_=>exists(Pair a b)end.
 split;[rewrite enc_pair;codes_equal|].
 split.
 - match goal with H:enc ?a = v 0,K:enc ?b = v 1|-_=>
   pose proof(ArithmeticCheckerOperations.ArithmeticCheckerOperations.encoded_pair a b)end.
   repeat match goal with H:ProofBinaryCodec.encode _ = _|-_=>rewrite H in *end.
   repeat match goal with H:length(ProofBinaryCodec.binary _) = _|-_=>rewrite H in *end;lia.
 - cbn [ProofBinaryCodec.binary length];rewrite length_app;
   repeat match goal with H:length(ProofBinaryCodec.binary _) = _|-_=>rewrite H end;reflexivity.
Qed.
Theorem code_bridge_valid:clause_valid code_bridge.
Proof. unfold code_bridge;start;unpack;eexists;eassumption. Qed.
Theorem proof_query_valid:clause_valid proof_query.
Proof.
 unfold proof_query;start;unpack;identify.
 match goal with H:ProofBinaryCodec.encode ?c = v 0|-_=>rewrite <-H;
   unfold ExplicitBinaryProofs.proof_check;rewrite ProofBinaryCodec.roundtrip end.
 unfold check;match goal with H:quotes _ _|-_=>apply H;lia end.
Qed.

(** A root shape test only: no consistency or typing inhabitant is assumed. *)
Lemma bottom_shape q x:
 enc(encode_judgment q)=pair(tag_number CVar)(pair(enc(encode_nat 0))
  (pair(tag_number GEmpty)(pair x(enc(encode_term NativeProofCodes.NativeProofCodes.Bottom)))))->
 match q with
 |@TypingJudgment 0 G t A=>term_eqb A NativeProofCodes.NativeProofCodes.Bottom=true
 |_=>False end.
Proof.
 destruct q as[n G|n G t A|n G t u A];cbn [encode_judgment];rewrite !enc_pair,enc_atom;intro E;
 apply pair_injective in E as[ET E];try discriminate.
 apply pair_injective in E as[EN E].
 assert(En:n=0).
 { apply ArithmeticTreeCodes.encode_injective in EN;pose proof(nat_roundtrip n)as H;
   change(decode_nat(encode_nat n)=Some n)in H;rewrite EN,nat_roundtrip in H;congruence. }
 subst n;apply pair_injective in E as[EG E];apply pair_injective in E as[Et EA].
 apply ArithmeticTreeCodes.encode_injective in EA;apply encode_term_injective in EA;subst A.
 reflexivity.
Qed.
Theorem bottom_query_valid:clause_valid bottom_query.
Proof.
 unfold bottom_query,tj;start;unpack;identify.
 match goal with H:ProofBinaryCodec.encode ?c = v 0|-_=>rewrite <-H;
   unfold ExplicitBinaryProofs.proof_of_bottom;rewrite ProofBinaryCodec.roundtrip end.
 unfold accepts_bottom;apply andb_true_iff;split.
 - unfold check;match goal with H:quotes _ _|-_=>apply H;lia end.
 - match goal with H:quotes ?q ?c|-_=>destruct H as[HC HT];unfold bottom_claim;rewrite HC,judgment_roundtrip;
   assert(HB:match q with @TypingJudgment 0 G t A=>term_eqb A NativeProofCodes.NativeProofCodes.Bottom=true|_=>False end)
     by(eapply bottom_shape;eassumption);destruct q as[n G|n G t A|n G t u A];try contradiction;
     destruct n;[exact HB|contradiction]end.
Qed.
End ArithmeticCheckerStructure.
Print Assumptions ArithmeticCheckerStructure.tree_node_valid.
Print Assumptions ArithmeticCheckerStructure.bottom_query_valid.
