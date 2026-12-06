(** Bounds on every field that occurs at a serialized reduction location.
    A StepCode contains precisely one contraction. Its substitution is paid
    once, irrespective of the number of surrounding congruence nodes. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes CertificateSerialization
 ProofBinaryCodec NormalizedHornProgramBounds ArithmeticTreeCodes ArithmeticCheckerProgram.
Import ListNotations NativeProofCodes.NativeProofCodes ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition certificate_bits (c:code) := ProofBinaryCodec.bitlength (ProofBinaryCodec.encode c).
Lemma size_bits c : code_size c<=certificate_bits c.
Proof. unfold certificate_bits;pose proof (proj1 (ProofBinaryCodec.encoded_size c));lia. Qed.
Definition beta_space F:=16*(NormalizedHornProgramBounds.magnitude F+1)^3.
Definition endpoint_space F:=beta_space F+4*F+8.
Lemma step_sizes n (p:StepCode n) : forall F,code_size (encode_step p)<=F ->
 code_size (encode_term (step_source p))<=4*code_size (encode_step p)+4 /\
 code_size (encode_term (step_target p))<=beta_space F+4*code_size (encode_step p).
Proof.
 induction p;intros F H;cbn [encode_step code_size] in H;
 try specialize (IHp F ltac:(lia));cbn [step_source step_target encode_step encode_term code_size];try lia.
 match goal with |- context[subst ?b ?u] =>
 pose proof (NormalizedHornProgramBounds.substitution_code _ b u (NormalizedHornProgramBounds.magnitude F)
   (NormalizedHornProgramBounds.term_field _ b F ltac:(lia))
   (NormalizedHornProgramBounds.term_field _ u F ltac:(lia))) end;unfold beta_space;lia.
Qed.
Lemma step_endpoints n (p:StepCode n) F : code_size (encode_step p)<=F ->
 code_size (encode_term (step_source p))<=endpoint_space F /\
 code_size (encode_term (step_target p))<=endpoint_space F.
Proof. intro H;pose proof (step_sizes _ p F H);unfold endpoint_space;lia. Qed.
Lemma equality_endpoints n (p:EqualityCode n) : forall F,code_size (encode_equality p)<=F ->
 code_size (encode_term (equality_source p))<=endpoint_space F /\
 code_size (encode_term (equality_target p))<=endpoint_space F.
Proof.
 induction p;intros F H;cbn [encode_equality code_size] in H;cbn [equality_source equality_target];
 try specialize (IHp F ltac:(lia));try specialize (IHp1 F ltac:(lia));try specialize (IHp2 F ltac:(lia));
 try lia;[unfold endpoint_space;lia|apply step_endpoints;lia].
Qed.

(** Pairing squares at each tree level. Its majorant is double exponential in
    structural size even when the tree is a chain. *)
Definition tree_cap m:=2^(8*4^m).
Lemma cap_mono a b : a<=b -> tree_cap a<=tree_cap b.
Proof. intro L;unfold tree_cap;apply Nat.pow_le_mono_r;[lia|apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;lia]. Qed.
Lemma cap_next m : tree_cap (S m)=(tree_cap m)^4.
Proof. unfold tree_cap;rewrite <-Nat.pow_mul_r;f_equal;cbn [Nat.pow];lia. Qed.
Lemma cap_large m : 32<=tree_cap m.
Proof. pose proof (cap_mono _ _ (Nat.le_0_l m));change (256<=tree_cap m) in H;lia. Qed.
Lemma cap_index m : m<=tree_cap m.
Proof. induction m;[lia|rewrite cap_next;pose proof (cap_large m)].
 set (z:=tree_cap m) in *;assert (E:z=32+(z-32)) by lia;rewrite E;cbn [Nat.pow];nia. Qed.
Lemma pair_cap m x y : x<=tree_cap m -> y<=tree_cap m -> pair x y<=tree_cap (S m).
Proof.
 intros X Y;rewrite cap_next;pose proof (cap_large m). set (z:=tree_cap m) in *.
 pose proof (Nat.mul_le_mono (x+y) (2*z) (x+y) (2*z) ltac:(lia) ltac:(lia)).
 unfold pair;assert (E:z=32+(z-32)) by lia.
 eapply Nat.le_trans with (m:=32+(2*z)*(2*z)+z);[lia|rewrite E;cbn [Nat.pow];nia].
Qed.
Lemma tree_price c : ArithmeticTreeCodes.encode c<=tree_cap (code_size c).
Proof.
 induction c;cbn [ArithmeticTreeCodes.encode code_size];[pose proof (tag_bound t);pose proof (cap_large 1);lia|].
 apply pair_cap; (eapply Nat.le_trans;[eassumption|apply cap_mono;lia]).
Qed.
Lemma call_cap op n e s t k :
 n<=tree_cap k -> e<=tree_cap k -> s<=tree_cap k -> t<=tree_cap k ->
 ArithmeticCheckerProgram.call op [n;e;s;t]<=tree_cap (5+k).
Proof.
 intros;unfold ArithmeticCheckerProgram.call;cbn [ArithmeticCheckerProgram.tuple].

 apply pair_cap;[eapply Nat.le_trans;[|apply cap_large];destruct op;cbn [ArithmeticCheckerProgram.opcode_number];lia|].
 do 4 (apply pair_cap;[eapply Nat.le_trans;[eassumption|apply cap_mono;lia]|]);lia.
Qed.
Definition field_level scope F:=scope+endpoint_space F+F.
Print Assumptions step_sizes.
Print Assumptions tree_price.
