(** Literal table checking and tree codes for finite Horn closure. Every
    emitted row cites an input ground rule and only earlier conclusions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationSyntaxBounds
  FiniteHornClosure FiniteHornExecution.
Import ListNotations.
Module FiniteHornTables.
Import FiniteHornClosure.FiniteHornClosure FiniteHornExecution.FiniteHornExecution
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds.
Fixpoint numbers_eqb xs ys:=match xs,ys with
| [],[]=>true|x::xs,y::ys=>Nat.eqb x y && numbers_eqb xs ys|_,_=>false end.
Definition rule_eqb r s:=Nat.eqb (conclusion r) (conclusion s) && numbers_eqb (premises r) (premises s).
Fixpoint check rs rows:=match rows with
| []=>true
| r::rows=>check rs rows && existsb (rule_eqb r) rs && enabled r (heads rows)
end.
Lemma numbers_equal xs : forall ys,numbers_eqb xs ys=true <-> xs=ys.
Proof.
  induction xs as [|x xs IH];intros [|y ys];cbn [numbers_eqb];try (split;congruence).
  rewrite andb_true_iff,Nat.eqb_eq,IH;split;[intros [-> ->];reflexivity|intro H;injection H;auto].
Qed.
Lemma rules_equal r s : rule_eqb r s=true <-> r=s.
Proof. destruct r as [r rs],s as [s ss];unfold rule_eqb;cbn [conclusion premises];
  rewrite andb_true_iff,Nat.eqb_eq,numbers_equal;split;[intros [-> ->];reflexivity|intro H;injection H;auto]. Qed.
Lemma rule_member r rs : existsb (rule_eqb r) rs=true <-> In r rs.
Proof. rewrite existsb_exists;split.
  - intros [s [HS HE]];apply rules_equal in HE;subst;exact HS.
  - intro H;exists r;split;[exact H|apply rules_equal;reflexivity]. Qed.
Theorem check_exact rs rows : check rs rows=true <-> table rs rows.
Proof.
  induction rows as [|r rows IH];cbn [check].
  - split;[intro;constructor|intro;reflexivity].
  - rewrite !andb_true_iff,rule_member,IH;split.
    + intros [[HT HR] HE];constructor;assumption.
    + intro H;inversion H;subst;auto.
Qed.
Corollary run_checked rs : check rs (fst (run rs))=true.
Proof. apply check_exact,run_table. Qed.
Theorem table_sound rs rows : table rs rows -> Forall (derived rs) (heads rows).
Proof.
  intro H;induction H;cbn [heads];[constructor|].
  constructor;[|exact IHtable];apply by_rule;[exact H0|].
  apply enabled_spec in H1;intros x HX;apply (proj1 (Forall_forall _ _) IHtable),H1,HX.
Qed.
Theorem checked_member rs rows x : check rs rows=true -> In x (heads rows) -> derived rs x.
Proof. intro H;apply Forall_forall,table_sound,check_exact,H. Qed.
Lemma table_rules rs rows : table rs rows -> incl rows rs.
Proof. intro H;induction H;intros s HS;[contradiction|destruct HS as [<-|HS];auto]. Qed.

Fixpoint encode_numbers xs:=match xs with []=>Atom NZero|x::xs=>Pair (encode_nat x) (encode_numbers xs) end.
Fixpoint decode_numbers c:=match c with
| Atom NZero=>Some []
| Pair x xs=>x<-decode_nat x;;xs<-decode_numbers xs;;Some (x::xs)
| _=>None end.
Definition encode_rule r:=Pair (encode_nat (conclusion r)) (encode_numbers (premises r)).
Definition decode_rule c:=match c with
| Pair x xs=>x<-decode_nat x;;xs<-decode_numbers xs;;Some (Rule x xs)
| _=>None end.
Fixpoint encode_table xs:=match xs with []=>Atom NZero|x::xs=>Pair (encode_rule x) (encode_table xs) end.
Fixpoint decode_table c:=match c with
| Atom NZero=>Some []
| Pair x xs=>x<-decode_rule x;;xs<-decode_table xs;;Some (x::xs)
| _=>None end.
Lemma numbers_roundtrip xs : decode_numbers (encode_numbers xs)=Some xs.
Proof. induction xs;cbn [encode_numbers decode_numbers];[reflexivity|rewrite nat_roundtrip;cbn [bind];rewrite IHxs;reflexivity]. Qed.
Lemma rule_roundtrip r : decode_rule (encode_rule r)=Some r.
Proof. destruct r;cbn [encode_rule decode_rule conclusion premises];rewrite nat_roundtrip;
  cbn [bind];rewrite numbers_roundtrip;reflexivity. Qed.
Theorem table_roundtrip rows : decode_table (encode_table rows)=Some rows.
Proof. induction rows;cbn [encode_table decode_table];[reflexivity|rewrite rule_roundtrip;
  cbn [bind];rewrite IHrows;reflexivity]. Qed.
Definition accepts rs c x:=match decode_table c with
| Some rows=>check rs rows && existsb (Nat.eqb x) (heads rows)|None=>false end.
Theorem accepts_sound rs c x : accepts rs c x=true -> derived rs x.
Proof. unfold accepts;destruct (decode_table c) as [rows|];[|discriminate].
  rewrite andb_true_iff,member;intros [HC HX];eapply checked_member;eassumption. Qed.
Theorem emitted_exact rs x : accepts rs (encode_table (fst (run rs))) x=true <-> derived rs x.
Proof. unfold accepts;rewrite table_roundtrip,run_checked;cbn [andb];rewrite member;apply run_exact. Qed.

Definition rule_bounded H r:=conclusion r<=H /\ Forall (fun x=>x<=H) (premises r).
Lemma numbers_size xs H : Forall (fun x=>x<=H) xs ->
  code_size (encode_numbers xs)<=1+(2*H+2)*length xs.
Proof.
  intro HS;induction HS;cbn [encode_numbers code_size length];[lia|].
  pose proof (nat_code_value_bound x);nia.
Qed.
Lemma rule_size r H : rule_bounded H r ->
  code_size (encode_rule r)<=(2*H+2)*(1+length (premises r))+1.
Proof.
  intros [HC HP];pose proof (numbers_size _ _ HP) as HT;pose proof (nat_code_value_bound (conclusion r)).
  cbn [encode_rule code_size];nia.
Qed.
Lemma table_size rows H : Forall (rule_bounded H) rows ->
  code_size (encode_table rows)<=1+(2*H+4)*weight rows.
Proof.
  intro HS;induction HS;cbn [encode_table code_size weight];[lia|].
  pose proof (rule_size _ _ H0);nia.
Qed.
Lemma member_weight r rs : In r rs -> 1+length (premises r)<=weight rs.
Proof. induction rs;cbn [In weight];[contradiction|intros [<-|H];[lia|specialize (IHrs H);lia]]. Qed.
Lemma included_weight rows rs : incl rows rs -> weight rows<=length rows*weight rs.
Proof.
  induction rows as [|r rows IH];intros HI;cbn [weight length];[lia|].
  assert (HR:In r rs) by (apply HI;left;reflexivity).
  assert (HT:incl rows rs) by (intros x HX;apply HI;right;exact HX).
  pose proof (member_weight _ _ HR);pose proof (IH HT);nia.
Qed.
Theorem emitted_size rs H : Forall (rule_bounded H) rs ->
  code_size (encode_table (fst (run rs)))<=1+(2*H+4)*weight rs^2.
Proof.
  intro HR;pose proof (table_rules _ _ (run_table rs)) as HI.
  assert (HT:Forall (rule_bounded H) (fst (run rs))).
  { apply Forall_forall;intros r HX;apply (proj1 (Forall_forall _ _) HR),HI,HX. }
  pose proof (table_size _ _ HT) as HC;pose proof (included_weight _ _ HI) as HW;
    pose proof (proj2 (run_size rs)) as HL;pose proof (length_weight rs) as HN.
  assert (HB:weight (fst (run rs))<=weight rs^2) by (cbn [Nat.pow];nia).
  eapply Nat.le_trans;[exact HC|apply Nat.add_le_mono_l,Nat.mul_le_mono_l,HB].
Qed.
End FiniteHornTables.
Print Assumptions FiniteHornTables.check_exact.
Print Assumptions FiniteHornTables.accepts_sound.
Print Assumptions FiniteHornTables.emitted_exact.
Print Assumptions FiniteHornTables.emitted_size.
