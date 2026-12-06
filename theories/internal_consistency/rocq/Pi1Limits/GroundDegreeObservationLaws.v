From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck DirectRRelationTables.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegree GroundDegreeObservation.
Import ListNotations.
Unset Implicit Arguments.

Lemma in_range c vs : Forall (fun i=>i<=c) vs -> forall i, nth i vs 0<=c.
Proof. induction 1;intros [|i];cbn;auto;lia. Qed.

Theorem valid c vs H : In H laws -> Forall (fun i=>i<=c) vs ->
 forallb (fun a=>truth c a vs) (hypotheses H)=true -> truth c (conclusion H) vs=true.
Proof.
 intros mem bounded. pose proof (in_range _ _ bounded 0).
 pose proof (in_range _ _ bounded 1). pose proof (in_range _ _ bounded 2).
 pose proof (in_range _ _ bounded 3).
 cbn [laws In] in mem.
 repeat destruct mem as [<-|mem]; try contradiction;
 cbn [hypotheses conclusion truth ends value forallb];
 repeat rewrite andb_true_r; repeat rewrite andb_true_iff;
 repeat rewrite Nat.eqb_eq;repeat rewrite Nat.leb_le;intros; intuition (try congruence; nia).
Qed.

Definition bool_leaf (bs:list bool) (answer:bool) :=
 let failure:=find (fun i=>negb(nth i bs true))(indices(length bs)) in
 fold_right (fun i b=>lambda (10+i)(negate(closed (@RelationTables.entry 0 (nth i bs true)))) b)
   (lambda 13 (closed (@RelationTables.entry 0 answer))
     (if answer then name 13 else call (name (10+option_rect (fun _=>nat) (fun i=>i) 0 failure)) (closed Codes.top_proof)))
   (indices(length bs)).

(** The longest Horn antecedent contains three tests (order congruence).
    All point leaves are therefore drawn from a fixed, exhaustively checked
    stock, even when the carrier and the enumeration of tuples grow. *)
Lemma branch_stock bs a : length bs<=3 -> (forallb (fun x=>x) bs=true -> a=true) ->
 Core.Typed ε (finish(bool_leaf bs a)) (RelationTables.boolean_horn bs a) /\
 bounded ε (finish(bool_leaf bs a)) 4.
Proof.
 destruct bs as [|b [|c [|d [|e tail]]]];cbn [length];try lia;
  repeat match goal with x:bool |- _ => destruct x end;cbn [forallb];intros _ ok;
  try solve [specialize (ok eq_refl);discriminate];
  match goal with |- Core.Typed _ ?t ?T /\ _ =>
    assert (wt:Core.Typed ε t T) by RkCheck.certify_with 32;
    split; [exact wt|apply (atom_sound 32 _ _ T); [vm_compute; reflexivity|exact wt]]
  end.
Qed.
Theorem point_certificate c H vs : In H laws -> Forall (fun i=>i<=c) vs ->
 let bs:=map (fun a=>truth c a vs)(hypotheses H) in let a:=truth c (conclusion H) vs in
 Core.Typed ε (finish(point_leaf c H vs)) (RelationTables.boolean_horn bs a) /\
 bounded ε (finish(point_leaf c H vs)) 4.
Proof.
 intros h cap;apply branch_stock.
 - rewrite length_map. cbn [laws In] in h;repeat destruct h as [<-|h];try contradiction;cbn;lia.
 - intro run. apply (valid c vs H h cap). revert run; generalize (hypotheses H); intro xs; induction xs; cbn; auto. rewrite !andb_true_iff; intuition.
Qed.
Print Assumptions point_certificate.
