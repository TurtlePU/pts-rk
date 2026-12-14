From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMLayout RAMFrameLanes RAMAncestors CompactMachine CompactRecords TreeEncoding PRAMScan PRAMRadix.
Import ListNotations.

Definition opens xs i:=Nat.b2n (tags xs i=?opcode cExtend).
Definition depth xs:=prefix (opens xs) (length xs).
Fixpoint tally ts:=match ts with []=>0|Some cExtend::rest=>S (tally rest)|_::rest=>tally rest end.
Lemma tally_words xs:depth xs=tally (map Framing.code xs).
Proof. induction xs as [|[ot e] xs IH];[reflexivity|];unfold depth;cbn [length];rewrite prefix_shift.
 change (Nat.b2n (opc ot=?opcode cExtend)+depth xs=tally (ot::map Framing.code xs));rewrite IH;destruct ot as [t|];try destruct t;reflexivity. Qed.
Lemma raw t:forall rest,tally (spell (raw_node t) rest)=tally rest.
Proof. induction t;try destruct o;intros;cbn [raw_node spell tally];rewrite ?IHt1,?IHt2;reflexivity. Qed.
Lemma arrows us:forall rest,tally (spell (arrows_node us) rest)=tally rest.
Proof. induction us as [|[k t] ts IH];intros;cbn [arrows_node spell tally];rewrite ?raw,?IH;reflexivity. Qed.
Lemma path p rest:tally (spell (trail_node p) rest)=tally rest.
Proof. destruct p;cbn [trail_node spell tally];now rewrite raw,arrows. Qed.
Lemma proof c:forall rest,tally (spell (proof_node c) rest)=tally rest.
Proof. induction c;intros;try destruct name;cbn [proof_node spell tally];repeat first [rewrite IHc|rewrite IHc1|rewrite IHc2|rewrite raw|rewrite path];reflexivity. Qed.
Lemma context d:forall rest,tally (spell (original_context d) rest)=length (forward d)+tally rest.
Proof. induction d;intros;cbn [forward original_context spell tally length];[reflexivity|rewrite IHd,proof,length_app;cbn [length];lia]. Qed.
Theorem context_count q:depth (emit 0 (original q) [])=length (forward (declarations q)).
Proof. rewrite tally_words,emitted_tags;unfold original;cbn [spell tally map];rewrite context,proof,raw;cbn [tally];lia. Qed.
