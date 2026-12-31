From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget MarkedCursor CompactViews CompactMachine ParallelJudgments
  PRAMCatalog.
Import ListNotations.

(** The body of an ordinary application can be charged once to its
    own syntax node. This includes the case where its result is
    demanded against a large shared theorem domain. *)
Definition body_weight q:=match q with descriptor inline_field (Some (beta b _))=>size b|_=>0 end.
Definition shared_weight r:=match r with wants_type q (statement_field _) _=>body_weight q|_=>0 end.
Definition shared_total:=fold_right (fun r n=>shared_weight r+n) 0.
Lemma shared_app xs ys : shared_total (xs++ys)=shared_total xs+shared_total ys.
Proof. induction xs;cbn [shared_total fold_right List.app] in *;lia. Qed.
Lemma read_occ_body h L G nm: body_weight (descriptor inline_field (read_occ h L G nm))=0.
Proof. destruct nm;cbn [read_occ body_weight];try reflexivity;destruct (_<?_);reflexivity. Qed.
Lemma body_charge c : forall h L G,let p:=plan_code c h L G in
  shared_total (obligations p)+body_weight (classifier p)<=length_code c.
Proof.
  induction c;intros h L G;cbn [plan_code];
   try match goal with gb:CompactMachine.bank |-context[match ?gb ?i with rank _ => _ | _ => _ end]=>destruct (gb i) as [r|j|k|o A B];try destruct o end;
   cbn [length_code classifier obligations shared_total fold_right shared_weight body_weight];rewrite ?read_occ_body,?shared_app;
   repeat match goal with I:forall h l g,_,u:code |-context [plan_code ?u ?h ?l ?g]=>
     let H:=fresh in pose proof (I h l g) as H;lazymatch type of H with context[plan_code u h l g]=>clear I end;cbv zeta in H end;try lia.
change (0+body_weight (descriptor inline_field (read_occ h L G name))<=1);rewrite read_occ_body;lia.

Qed.
Theorem shared_file_charge f : shared_total (requests f)<=words f.
Proof. induction f;cbn [requests words shared_total fold_right shared_weight];[lia|];rewrite shared_app;
    pose proof (body_charge proof 0 blank_bank (declarations f));cbv zeta in H;lia. Qed.
Lemma request_count c:forall h L G,length (obligations (plan_code c h L G))<=4*length_code c.
Proof.
  induction c;intros h L G;cbn [plan_code];
   try match goal with gb:CompactMachine.bank |-context[match ?gb ?i with rank _ => _ | _ => _ end]=>destruct (gb i) as [r|j|k|o A B];try destruct o end;
   cbn [length_code obligations length];rewrite ?length_app;
   repeat match goal with I:forall h l g,_,u:code |-context [plan_code ?u ?h ?l ?g]=>
     let H:=fresh in pose proof (I h l g) as H;lazymatch type of H with context[plan_code u h l g]=>clear I end end;lia.
Qed.
Theorem file_requests f : length (requests f)<=4*words f.
Proof. induction f;cbn [requests words length];[lia|];rewrite length_app;pose proof (request_count proof 0 blank_bank (declarations f));lia. Qed.

Definition inline_weight r:=literal_weight r+shared_weight r+rank_weight r+1.
Definition ordinary_mass rs:=fold_right (fun r n=>inline_weight r+n) 0 rs.
Lemma ordinary_cost rs : ordinary_mass rs=literal_total rs+shared_total rs+rank_total rs+length rs.
Proof. induction rs as [|r rs IH];[reflexivity|].
  change (inline_weight r+ordinary_mass rs=literal_weight r+literal_total rs+(shared_weight r+shared_total rs)+(rank_weight r+rank_total rs)+S (length rs));unfold inline_weight;lia. Qed.
Theorem ordinary_file_mass f : ordinary_mass (requests f)<=9*words f.
Proof. rewrite ordinary_cost;pose proof (inline_file_budget f);pose proof (rank_file_budget f);pose proof (shared_file_charge f);pose proof (file_requests f);lia. Qed.
