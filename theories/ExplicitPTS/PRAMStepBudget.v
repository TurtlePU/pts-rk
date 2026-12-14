From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents
 CompactRecords ClosedTarget RawIntervals PRAMScan PRAMProgram PRAMState PRAMMatrix PRAMStepCells PRAMStepPlan PRAMStepOpen PRAMStepMark.
Import ListNotations.

Lemma disjoint_total (f:nat->nat) n:
 (forall i,i<n->i+f i<n)->(forall i j,i<n->i<j<=i+f i->f j=0)->prefix f n<=n.
Proof.
 intros Range Empty;assert (Suffix:forall l k,k+l=n->prefix f n<=prefix f k+l).
 { induction l as [l IH] using (well_founded_induction lt_wf);intros k K;destruct l as [|l];[replace k with n by lia;lia|].
   set (w:=f k);assert (B:k+w<n) by (apply Range;lia).
   specialize (IH (l-w) ltac:(lia) (S k+w) ltac:(lia)).
   assert (Zero:prefix (fun j=>f (S k+j)) w=0).
   { rewrite <- (Nat.mul_0_r w),<-prefix_constant;apply prefix_agrees;intros j J;apply (Empty k (S k+j));lia. }
   rewrite prefix_block,Zero in IH;cbn [prefix] in IH;unfold w in *;lia. }
 specialize (Suffix n 0 eq_refl);exact Suffix.
Qed.
Lemma raw_quiet xs t:forall p,placed xs p (raw_node t)->forall j,j<ClosedTarget.size t->tags xs (p+j)<>opcode_step.
Proof. induction t as [r|u|i|o a IH b J];intros p P [|j] K;
 try solve [cbn [ClosedTarget.size] in K;lia];
 try solve [rewrite Nat.add_0_r;unfold tags;rewrite (located_head _ _ _ P);destruct o || idtac;discriminate].
 pose proof (children_placed _ _ _ P) as [L [R _]];rewrite raw_length in R;cbn [ClosedTarget.size] in K;
 destruct (Nat.ltb_spec j (ClosedTarget.size a)) as [Left|Right].
 - replace (p+S j) with (S p+j) by lia;apply (IH _ L _ Left).
 - replace (p+S j) with (S p+ClosedTarget.size a+(j-ClosedTarget.size a)) by lia;apply (J _ R);lia.
Qed.
Lemma actual_step xs p:physical_tree xs->p<length xs->tags xs p=opcode_step->exists t,placed xs (S p) (raw_node t).
Proof. intros [root [H [X Len]]] P Tag;destruct (all_nodes xs root 0 H X p ltac:(lia)) as [y [Y Form]];
 unfold tags in Tag;rewrite (located_head _ _ _ Y) in Tag;
 destruct y;cbn [top] in Tag;destruct t;try discriminate;cbn [shape Framing.layout snd] in Form;
 repeat match goal with W:_ /\ _ |- _=>destruct W end;try discriminate.
 match goal with W:[_;_]=[_;_] |- _=>injection W as A B;destruct (raw_inverse y1 ltac:(assumption) ltac:(symmetry;exact A)) as [t ->] end;
 exists t;apply (proj1 (children_placed _ _ _ Y)). Qed.
Lemma no_step m s i:s 1 i<>opcode_step->width_for m s i=0.
Proof. intro I;unfold width_for;rewrite clear_value;unfold select_step;rewrite (proj2 (Nat.eqb_neq _ _) I);reflexivity. Qed.
Lemma step_extent m s i:width_for m s i<=s 98 (S i).
Proof. unfold width_for;destruct (clear (information m s i));cbn [information Nat.b2n Nat.mul gap];lia. Qed.
Theorem step_capacity xs m s:physical_tree xs->(forall p,s 1 p=tags xs p)->
 (forall p v,placed xs p (raw_node v)->s 98 p=ClosedTarget.size v)->prefix (width_for m s) (length xs)<=length xs.
Proof. intros Tree Tag Raw;apply disjoint_total.
 - intros i I;destruct (Nat.eq_dec (s 1 i) opcode_step) as [Active|Other];[|rewrite no_step by exact Other;lia].
   rewrite Tag in Active;destruct (actual_step _ _ Tree I Active) as [t P];pose proof (located_size _ _ _ P) as L;rewrite raw_length in L;
   pose proof (step_extent m s i);rewrite (Raw _ _ P) in H;lia.
 - intros i j I J;destruct (Nat.eq_dec (s 1 i) opcode_step) as [Active|Other];[|rewrite no_step in J by exact Other;lia].
   rewrite Tag in Active;destruct (actual_step _ _ Tree I Active) as [t P];pose proof (step_extent m s i);rewrite (Raw _ _ P) in H;
   apply no_step;rewrite Tag;replace j with (S i+(j-S i)) by lia;apply (raw_quiet _ _ _ P);lia.
Qed.
