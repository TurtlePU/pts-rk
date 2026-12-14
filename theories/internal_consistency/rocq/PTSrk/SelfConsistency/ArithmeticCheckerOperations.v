(** Native specification identities for the literal cutoff operations and
    original binary encoding used by the arithmetic checker program. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia PArith.Pnat NArith.NArith.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ProofBinaryCodec.
Import ListNotations.
Module ArithmeticCheckerOperations.
Definition shift_index k i:=if i<?k then i else S i.
Definition replacement k u i:=if i<?k then Some(var_code i)
 else if i=?k then Some u else Some(var_code(Nat.pred i)).
Lemma shift_zero i:shift_index 0 i=S i.
Proof. reflexivity. Qed.
Lemma shift_binder k i:lift_renaming(shift_index k)i=shift_index(S k)i.
Proof.
 destruct i;[reflexivity|].
 change(S(if i<?k then i else S i)=(if i<?k then S i else S(S i))).
 destruct(i<?k);reflexivity.
Qed.
Lemma rename_agreement c:forall rho sigma,(forall i,rho i=sigma i)->raw_rename rho c=raw_rename sigma c.
Proof.
 revert c;fix IH 1;intros c rho sigma H.
 destruct c as[tag|a b];[reflexivity|];destruct a as[tag|a a'];[|reflexivity].
 destruct tag;try reflexivity;cbn [raw_rename].
 - destruct(decode_nat b);cbn [bind];[rewrite H;reflexivity|reflexivity].
 - destruct b as[tag|x y];[reflexivity|].
   rewrite(IH x rho sigma H),(IH y(lift_renaming rho)(lift_renaming sigma));
     [reflexivity|intros[|i];cbn [lift_renaming];auto].
 - destruct b as[tag|x y];[reflexivity|].
   rewrite(IH x rho sigma H),(IH y(lift_renaming rho)(lift_renaming sigma));
     [reflexivity|intros[|i];cbn [lift_renaming];auto].
 - destruct b as[tag|x y];[reflexivity|].
   rewrite(IH x rho sigma H),(IH y rho sigma H);reflexivity.
Qed.
Lemma replacement_zero u i:replacement 0 u i=substitution_environment u i.
Proof. destruct i;reflexivity. Qed.
Lemma replacement_binder k u v:raw_rename S u=Some v->
 forall i,lift_replacement(replacement k u)i=replacement(S k)v i.
Proof.
 intro HU;intros[|i];[reflexivity|].
 change((c <- (if i<?k then Some(var_code i) else if i=?k then Some u else Some(var_code(Nat.pred i))) ;;
   raw_rename S c)=(if i<?k then Some(var_code(S i))else if i=?k then Some v else Some(var_code i))).
 destruct(i<?k)eqn:HL;cbn [bind].
 - unfold var_code;cbn [raw_rename];rewrite nat_roundtrip;reflexivity.
 - destruct(i=?k)eqn:HE;cbn [bind];[exact HU|].
   unfold var_code;cbn [raw_rename];rewrite nat_roundtrip;cbn [bind].
   apply Nat.ltb_ge in HL;apply Nat.eqb_neq in HE;destruct i;[lia|reflexivity].
Qed.
Lemma replace_agreement c:forall sigma tau,(forall i,sigma i=tau i)->raw_replace sigma c=raw_replace tau c.
Proof.
 revert c;fix IH 1;intros c sigma tau H.
 destruct c as[tag|a b];[reflexivity|];destruct a as[tag|a a'];[|reflexivity].
 destruct tag;try reflexivity;cbn [raw_replace].
 - destruct(decode_nat b);cbn [bind];[apply H|reflexivity].
 - destruct b as[tag|x y];[reflexivity|].
   rewrite(IH x sigma tau H),(IH y(lift_replacement sigma)(lift_replacement tau));
     [reflexivity|intros[|i];cbn [lift_replacement];[reflexivity|rewrite H;reflexivity]].
 - destruct b as[tag|x y];[reflexivity|].
   rewrite(IH x sigma tau H),(IH y(lift_replacement sigma)(lift_replacement tau));
     [reflexivity|intros[|i];cbn [lift_replacement];[reflexivity|rewrite H;reflexivity]].
 - destruct b as[tag|x y];[reflexivity|].
   rewrite(IH x sigma tau H),(IH y sigma tau H);reflexivity.
Qed.
Import ProofBinaryCodec.
Lemma pack_app xs:forall ys,
 Pos.to_nat(pack(xs++ys))+2^length xs=Pos.to_nat(pack xs)+2^length xs*Pos.to_nat(pack ys).
Proof.
 induction xs as[|b xs IH];intro ys;cbn [pack length List.app Nat.pow];[lia|].
 specialize(IH ys);destruct b;cbn [pack];rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;lia.
Qed.
Lemma encoded_pair a b:
 ProofBinaryCodec.encode(Pair a b)+2^(S(length(binary a)))=
 S(ProofBinaryCodec.encode a+ProofBinaryCodec.encode a)+2^(S(length(binary a)))*ProofBinaryCodec.encode b.
Proof.
 unfold ProofBinaryCodec.encode;cbn [binary pack N.to_nat];rewrite Pos2Nat.inj_xI.
 pose proof(pack_app(binary a)(binary b));cbn [Nat.pow];lia.
Qed.
End ArithmeticCheckerOperations.
Print Assumptions ArithmeticCheckerOperations.replacement_binder.
Print Assumptions ArithmeticCheckerOperations.encoded_pair.
