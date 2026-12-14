From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PRAMCompare PRAMRows PRAMScan PRAMProgram PRAMState
 PRAMColumns PRAMExpressions PRAMKernels PRAMMatrix PRAMRagged.
Import ListNotations.

(** All variable-width hole expansions use a single global scan. The
    prefix before the row is subtracted at the target, at every slot
    and when testing the final row length. *)
Definition width_form:=choose (cell 228) (lit 1) (load 235 (cell 220)).
Definition displacement col row arg:=sub (start col arg) (start col (start 218 row)).
Definition expansions cap:=
 [atrow cap 239 width_form;summed cap 239;
  atrow cap 240 (add (load 223 (cell 220)) (displacement 239 (cell 220) index))].
Definition expand_width (s:store) i:=if s 228 i=?0 then s 235 (s 220 i) else 1.
Definition scanned n (f:bank):=padded n (fun j=>prefix (padded n f) (S j)).
Lemma relative_prefix cap f a k:a+k<=cap->
 before (scanned cap f) (a+k)-before (scanned cap f) a=prefix (fun j=>f (a+j)) k.
Proof.
 intros Room;assert (A:forall t,t<=cap->before (scanned cap f) t=prefix f t).
 { intros [|t] T;[reflexivity|cbn [before];unfold scanned,padded;rewrite (proj2 (Nat.ltb_lt t cap) ltac:(lia));
    apply prefix_agrees;intros j J;now rewrite (proj2 (Nat.ltb_lt j cap) ltac:(lia))]. }
 rewrite !A by lia;rewrite prefix_block;lia.
Qed.
Lemma before_equal a b t:(forall j,j<t->a j=b j)->before a t=before b t.
Proof. intros E;destruct t;[reflexivity|cbn;apply E;lia]. Qed.
Lemma expansions_value cap s:let z:=semantics (expansions cap) s in
 (forall i,z 239 i=scanned cap (expand_width s) i) /\
 (forall row k a,a=before (s 218) row->s 220 (a+k)=row->a+k<cap->
  z 240 (a+k)=s 223 row+prefix (fun j=>expand_width s (a+j)) k) /\
 forall p,p<>239->p<>240->forall i,z p i=s p i.
Proof.
 intro z;set (a:=step (atrow cap 239 width_form) s);set (b:=step (summed cap 239) a).
 assert (A:forall i,a 239 i=padded cap (expand_width s) i).
 { intro i;unfold a;destruct (Nat.ltb_spec i cap) as [I|I].
   - rewrite at_self by exact I;unfold width_form;rewrite choose_value;unfold padded;now rewrite (proj2 (Nat.ltb_lt _ _) I).
   - cbv beta iota zeta delta [step atrow update assign count port formula];rewrite Nat.eqb_refl;unfold padded;rewrite (proj2 (Nat.ltb_ge _ _) I);reflexivity. }
 assert (B:forall i,b 239 i=scanned cap (expand_width s) i).
 { intro i;change (padded cap (fun j=>prefix (a 239) (S j)) i=scanned cap (expand_width s) i).
   unfold scanned,padded;destruct (_<?_);auto;apply prefix_agrees;auto. }
 assert (K:forall p,p<>239->forall i,b p i=s p i).
 { intros p P i;unfold b;cbv beta iota zeta delta [step assign];rewrite (proj2 (Nat.eqb_neq 239 p) ltac:(congruence));unfold a;apply at_other;lia. }
 change z with (step (atrow cap 240 (add (load 223 (cell 220)) (displacement 239 (cell 220) index))) b).
 split;[intros i;rewrite at_other by lia;apply B|];split;[|intros;rewrite at_other,K by lia;reflexivity].
 intros row k start0 E R I;rewrite at_self by exact I;unfold displacement;cbn [sub add value calculate];rewrite !start_value;
 cbn [value cell];repeat rewrite K by lia;rewrite R;rewrite (before_equal (b 218) (s 218) row) by (intros;apply K;lia);rewrite <-E;f_equal.
 rewrite (before_equal (b 239) (scanned cap (expand_width s)) (start0+k)) by auto.
 rewrite (before_equal (b 239) (scanned cap (expand_width s)) start0) by auto;apply relative_prefix;lia.
Qed.
Lemma local_width s row a ps v k:(forall i,i<length ps->s 220 (a+i)=row /\s 228 (a+i)=word_at ps i)->s 235 row=v->k<=length ps->
 prefix (fun j=>expand_width s (a+j)) k=offset v ps k.
Proof.
 intros Slots Len I;rewrite offset_spec by exact I;apply prefix_agrees;intros j J;destruct (Slots j ltac:(lia)) as [R W];
 unfold expand_width;rewrite R,W,Len;unfold word_at,width_bank;destruct (nth j ps None);reflexivity.
Qed.
