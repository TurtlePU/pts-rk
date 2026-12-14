(** Costed finite closure and its actual proof table. Rules are retained from
    the explicit input; every premise points to an earlier conclusion. Costs
    count list constructors, branches and natural-number word comparisons. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import FiniteHornClosure.
Import ListNotations.
Module FiniteHornExecution.
Import FiniteHornClosure.FiniteHornClosure.

Fixpoint member_run x xs : bool*nat:=match xs with
| []=>(false,1)
| y::ys=>if Nat.eqb x y then (true,2)
  else let r:=member_run x ys in (fst r,2+snd r)
end.
Fixpoint enabled_run ps xs : bool*nat:=match ps with
| []=>(true,1)
| p::ps=>let m:=member_run p xs in
  if fst m then let r:=enabled_run ps xs in (fst r,1+snd m+snd r)
  else (false,1+snd m)
end.
Definition heads_run xs:=(heads xs,1+length xs).
Definition add_run r xs : list rule*nat:=
  let hs:=heads_run xs in let m:=member_run (conclusion r) (fst hs) in
  if fst m then (xs,2+snd hs+snd m) else
  let e:=enabled_run (premises r) (fst hs) in
  (if fst e then r::xs else xs,3+snd hs+snd m+snd e).
Fixpoint scan_run rs xs : list rule*nat:=match rs with
| []=>(xs,1)
| r::rs=>let a:=add_run r xs in let q:=scan_run rs (fst a) in
  (fst q,1+snd a+snd q)
end.
Fixpoint iterate_run k rs xs : list rule*nat:=match k with
| 0=>(xs,1)
| S k=>let s:=scan_run rs xs in let q:=iterate_run k rs (fst s) in
  (fst q,1+snd s+snd q)
end.
Definition run rs:=iterate_run (S (length rs)) rs [].

Lemma member_value x xs : fst (member_run x xs)=existsb (Nat.eqb x) xs.
Proof. induction xs;cbn [member_run existsb fst];[reflexivity|];destruct (Nat.eqb x a);cbn;auto. Qed.
Lemma member_work x xs : snd (member_run x xs)<=2*length xs+1.
Proof. induction xs;cbn [member_run length snd];[lia|];destruct (Nat.eqb x a);cbn [snd];lia. Qed.
Lemma enabled_value ps xs : fst (enabled_run ps xs)=forallb (fun p=>existsb (Nat.eqb p) xs) ps.
Proof. induction ps;cbn [enabled_run forallb fst];[reflexivity|];rewrite member_value;destruct (existsb _ _);cbn;auto. Qed.
Lemma enabled_work ps xs : snd (enabled_run ps xs)<=1+length ps*(2*length xs+2).
Proof.
  induction ps;cbn [enabled_run length snd];[lia|].
  pose proof (member_work a xs);destruct (fst (member_run a xs));cbn [snd];nia.
Qed.
Lemma add_value r xs : heads (fst (add_run r xs))=add r (heads xs).
Proof.
  unfold add_run,heads_run,add;cbn [fst];rewrite member_value.
  destruct (existsb _ _);[reflexivity|];rewrite enabled_value;unfold enabled;destruct (forallb _ _);reflexivity.
Qed.
Lemma add_length r xs : length (fst (add_run r xs))<=S (length xs).
Proof. unfold add_run,heads_run;cbn [fst];
  destruct (fst (member_run (conclusion r) (heads xs))),
    (fst (enabled_run (premises r) (heads xs)));cbn [fst length];lia. Qed.
Lemma add_work r xs : snd (add_run r xs)<=8*(length (premises r)+1)*(length xs+1).
Proof.
  pose proof (member_work (conclusion r) (heads xs)) as HM;
    pose proof (enabled_work (premises r) (heads xs)) as HE.
  assert (HL:length (heads xs)=length xs) by apply length_map.
  rewrite HL in HM,HE.
  unfold add_run,heads_run;cbn [fst snd].
  destruct (fst (member_run _ _));cbn [snd];nia.
Qed.
Lemma scan_value rs : forall xs,heads (fst (scan_run rs xs))=scan rs (heads xs).
Proof.
  induction rs;intros xs;cbn [scan_run scan fst];[reflexivity|].
  rewrite IHrs,add_value;reflexivity.
Qed.
Lemma scan_length rs : forall xs,length (fst (scan_run rs xs))<=length xs+length rs.
Proof.
  induction rs;intros xs;cbn [scan_run fst length];[lia|].
  pose proof (IHrs (fst (add_run a xs)));pose proof (add_length a xs);lia.
Qed.
Lemma iterate_value k rs : forall xs,heads (fst (iterate_run k rs xs))=iterate k rs (heads xs).
Proof. induction k;intros xs;cbn [iterate_run iterate fst];[reflexivity|rewrite IHk,scan_value;reflexivity]. Qed.
Corollary run_value rs : heads (fst (run rs))=close rs.
Proof. apply iterate_value. Qed.

Inductive table rs : list rule->Prop:=
| table_nil : table rs []
| table_cons r xs : table rs xs -> In r rs -> enabled r (heads xs)=true -> table rs (r::xs).
Lemma add_table rs r xs : table rs xs -> In r rs -> table rs (fst (add_run r xs)).
Proof.
  intros HX HR;unfold add_run,heads_run;cbn [fst];rewrite member_value.
  destruct (existsb _ _);[exact HX|].
  rewrite enabled_value;change (table rs (if enabled r (heads xs) then r::xs else xs)).
  destruct (enabled r (heads xs)) eqn:E;[constructor;assumption|exact HX].
Qed.
Lemma scan_table rs all : incl rs all -> forall xs,table all xs -> table all (fst (scan_run rs xs)).
Proof.
  induction rs;intros HI xs HX;cbn [scan_run fst];[exact HX|].
  apply IHrs;[intros r HR;apply HI;right;exact HR|].
  apply add_table;[exact HX|apply HI;left;reflexivity].
Qed.
Lemma iterate_table k rs : forall xs,table rs xs -> table rs (fst (iterate_run k rs xs)).
Proof. induction k;intros xs HX;cbn [iterate_run fst];[exact HX|apply IHk,scan_table;[apply incl_refl|exact HX]]. Qed.
Theorem run_table rs : table rs (fst (run rs)).
Proof. apply iterate_table,table_nil. Qed.
Theorem run_size rs : NoDup (heads (fst (run rs))) /\ length (fst (run rs))<=length rs.
Proof.
  pose proof (close_size rs) as [HN [HL HI]];rewrite <-run_value in HN,HL.
  unfold heads in HL;rewrite map_length in HL;auto.
Qed.
Theorem run_exact rs x : In x (heads (fst (run rs))) <-> derived rs x.
Proof. rewrite run_value;split;[apply Forall_forall,close_sound|apply close_complete]. Qed.

Fixpoint weight rs:=match rs with []=>0|r::rs=>1+length (premises r)+weight rs end.
Lemma length_weight rs : length rs<=weight rs.
Proof. induction rs;cbn [length weight];lia. Qed.
Theorem scan_work rs : forall xs,
  snd (scan_run rs xs)<=1+9*weight rs*(length xs+length rs+1).
Proof.
  induction rs as [|r rs IH];intros xs;cbn [scan_run snd];[cbn [weight];lia|].
  pose proof (IH (fst (add_run r xs))) as HQ;pose proof (add_work r xs) as HA;
    pose proof (add_length r xs) as HL.
  eapply Nat.le_trans with (m:=1+8*(length (premises r)+1)*(length xs+1)+
    (1+9*weight rs*(S (length xs)+length rs+1))).
  - assert (HB:1+9*weight rs*(length (fst (add_run r xs))+length rs+1)<=
      1+9*weight rs*(S (length xs)+length rs+1)) by nia;lia.
  - cbn [weight length];nia.
Qed.
Theorem iterate_work k rs : forall xs,
  snd (iterate_run k rs xs)<=1+10*k*(weight rs+1)*(length xs+k*length rs+length rs+1).
Proof.
  induction k as [|k IH];intros xs;cbn [iterate_run snd];[lia|].
  pose proof (IH (fst (scan_run rs xs))) as HQ;
    pose proof (scan_work rs xs) as HS;pose proof (scan_length rs xs) as HL.
  assert (HB:1+10*k*(weight rs+1)*(length (fst (scan_run rs xs))+k*length rs+length rs+1)<=
    1+10*k*(weight rs+1)*(length xs+length rs+k*length rs+length rs+1)) by nia.
  eapply Nat.le_trans with (m:=1+(1+9*weight rs*(length xs+length rs+1))+
    (1+10*k*(weight rs+1)*(length xs+length rs+k*length rs+length rs+1)));[lia|].
  nia.
Qed.
Theorem run_work rs : snd (run rs)<=40*(weight rs+1)^4.
Proof.
  pose proof (iterate_work (S (length rs)) rs []) as HW;pose proof (length_weight rs) as HL.
  unfold run;cbn [length] in HW.
  eapply Nat.le_trans;[exact HW|].
  eapply Nat.le_trans with (m:=1+10*(weight rs+1)*(weight rs+1)*
    ((weight rs+1)*weight rs+weight rs+1)).
  - repeat apply Nat.add_le_mono;try reflexivity.
    apply Nat.mul_le_mono;[apply Nat.mul_le_mono;[lia|reflexivity]|nia].
  - cbn [Nat.pow];nia.
Qed.
End FiniteHornExecution.
Print Assumptions FiniteHornExecution.run_value.
Print Assumptions FiniteHornExecution.run_table.
Print Assumptions FiniteHornExecution.run_size.
Print Assumptions FiniteHornExecution.run_exact.
Print Assumptions FiniteHornExecution.run_work.
