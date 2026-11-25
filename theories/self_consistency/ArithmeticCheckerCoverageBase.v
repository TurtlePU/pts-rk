(** Construction rules for computations of the fixed arithmetic checker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia PArith.Pnat NArith.NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ProofBinaryCodec
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerProgram
 ArithmeticCheckerRules ArithmeticCheckerMeaning ArithmeticCheckerRuleSoundness ArithmeticCheckerStructure.
Import ListNotations.
Module ArithmeticCheckerCoverageBase.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerMeaning.ArithmeticCheckerMeaning
 ArithmeticCheckerRuleSoundness.ArithmeticCheckerRuleSoundness ArithmeticCheckerStructure.ArithmeticCheckerStructure.
Definition computes op xs:=derived program(call op xs).
Definition valuation(xs:list nat)i:=nth i xs 0.
Lemma clause_result c v x:In c program->term_value v(head c)=x->
 Forall(satisfies v)(guards c)->derived_list program(map(term_value v)(premises c))->derived program x.
Proof. intros HC <- HG HP;eapply use_clause;eassumption. Qed.
Ltac member :=unfold program,primitives,rules;rewrite !in_app_iff;cbn [In];tauto.
Ltac values :=
 cbn [positive_one positive_even positive_odd natural_zero natural_positive scope_sort scope_variable scope_binder scope_application context_empty context_extend shift_sort shift_below shift_above shift_binder shift_application subst_sort subst_below subst_selected subst_above subst_binder subst_application lookup_zero lookup_successor maximum_left maximum_right children_nil children_cons tree_node binary_atom binary_pair code_bridge proof_query bottom_query head premises guards make map];repeat rewrite invoke_value;cbn [map];
 unfold cj,tj,ej,binary,unary,atom,nc,codes;
 repeat first[rewrite pair_value|rewrite numeral_value|rewrite literal_value];
 cbn [term_value valuation nth map];repeat rewrite numeral_value.
Ltac execute clause_code xs:=unfold computes;eapply clause_result with(c:=clause_code)(v:=valuation xs);
 [member| | |];try(values;reflexivity);try solve[values;constructor].

Lemma atom_member tag:In(binary_atom tag)program.
Proof.
 unfold program;apply in_or_app;right;apply in_or_app;left;apply in_map.
 destruct tag;unfold all_tags;cbn [In];tauto.
Qed.
Theorem binary_coverage c:computes Binary[enc c;ProofBinaryCodec.encode c;length(ProofBinaryCodec.binary c)].
Proof.
 induction c as[tag|a HA b HB].
 - unfold computes;eapply clause_result with(c:=binary_atom tag)(v:=valuation[]).
   + apply atom_member.
   + values;rewrite encoded_atom,binary_atom_length;reflexivity.
   + constructor.
   + constructor.
 - unfold computes;eapply clause_result with(c:=binary_pair)
    (v:=valuation[enc a;enc b;ProofBinaryCodec.encode(Pair a b);ProofBinaryCodec.encode a;
      length(ProofBinaryCodec.binary a);ProofBinaryCodec.encode b;length(ProofBinaryCodec.binary b)]).
   + member.
   + values;rewrite enc_pair;cbn [ProofBinaryCodec.binary length];rewrite length_app;reflexivity.
   + apply Forall_cons;[|constructor];unfold satisfies, constraint_formula;
     cbn [ArithmeticTraceSyntax.ArithmeticTraceSyntax.functional holds];values.
     apply ArithmeticCheckerOperations.ArithmeticCheckerOperations.encoded_pair.
   + values;apply derived_cons;[exact HA|apply derived_cons;[exact HB|constructor]].
Qed.
Theorem code_coverage c:computes Code[enc c].
Proof.
 unfold computes;eapply clause_result with(c:=code_bridge)
  (v:=valuation[enc c;ProofBinaryCodec.encode c;length(ProofBinaryCodec.binary c)]).
 - member.
 - values;reflexivity.
 - constructor.
 - values;apply derived_cons;[apply binary_coverage|constructor].
Qed.
Theorem positive_coverage p:computes Positive[enc(encode_positive p);Pos.to_nat p].
Proof.
 induction p as[p IH|p IH|].
 - execute positive_odd [enc(encode_positive p);Pos.to_nat p].
   + values;cbn [encode_positive];rewrite enc_pair,enc_atom,Pos2Nat.inj_xI;
     replace(Pos.to_nat p+Pos.to_nat p)with(2*Pos.to_nat p)by lia;reflexivity.
   + values;apply derived_cons;[exact IH|constructor].
 - execute positive_even [enc(encode_positive p);Pos.to_nat p].
   + values;cbn [encode_positive];rewrite enc_pair,enc_atom,Pos2Nat.inj_xO;
     replace(Pos.to_nat p+Pos.to_nat p)with(2*Pos.to_nat p)by lia;reflexivity.
   + values;apply derived_cons;[exact IH|constructor].
 - execute positive_one (@nil nat).
Qed.
Theorem natural_coverage n:computes Natural[enc(encode_nat n);n].
Proof.
 pose proof(Nat2N.id n)as H;destruct(N.of_nat n)as[|p]eqn:E.
 - cbn [N.to_nat]in H;subst n;execute natural_zero (@nil nat).
 - rewrite <-H;unfold encode_nat;rewrite N2Nat.id;
   change(computes Natural[enc(encode_positive p);Pos.to_nat p]).
   execute natural_positive [enc(encode_positive p);Pos.to_nat p].
   values;apply derived_cons;[apply positive_coverage|constructor].
Qed.
End ArithmeticCheckerCoverageBase.
Print Assumptions ArithmeticCheckerCoverageBase.binary_coverage.
Print Assumptions ArithmeticCheckerCoverageBase.natural_coverage.
