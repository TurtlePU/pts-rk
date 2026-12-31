From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMStepMark PRAMArrows PRAMMarkIndex
 PRAMWordViews PRAMSourceCode PRAMHeads PRAMDescriptors PRAMRangePort PRAMProbeLevels PRAMFormParts PRAMOrdinaryRows PRAMSimplePlan PRAMSimpleRun.
Import ListNotations.

Lemma mask_bin a b e:binary a->binary b->binary e->binary (a*(b*e)).
Proof. intros;repeat apply binary_mul;assumption. Qed.
Lemma virtual_root rows s flag x y t:shape_repr rows s flag x y t->flag=true->is_product t=true.
Proof. intros P ->;destruct P as [a [b [-> _]]];reflexivity. Qed.
Lemma identical_products t u:is_product t=true->is_product u=true->
 (fst (decomposition t)=fst (decomposition u) /\snd (decomposition t)=snd (decomposition u)<->t=u).
Proof. destruct t as [| | |o a b],u as [| | |v c d];try discriminate;destruct o,v;try discriminate;cbn [decomposition fst snd];intuition congruence. Qed.
Theorem simple_equal q w top rows sizes s r x y:r<q->0<length rows->fits w (section_text rows)->memory_image w top rows sizes s->available s r=true->
 shape_repr rows s (source_virtual s r) (primary s r) (s 323 r) x->shape_repr rows s (target_virtual s r) (s 325 r) (s 326 r) y->
 let z:=semantics (simple_requests q (length rows)) s in binary (z 273 r) /\(z 273 r=1 <->x=y).
Proof.
 intros R Nonempty Fits IM Av X Y z;set (text:=section_text rows) in *;assert (Len:length text=length rows) by (unfold text,section_text;apply length_map).
 destruct (simple_reads q w text s r R ltac:(lia) Fits (proj1 IM)) as [_ [l [rr [L [D [Out [Left Right]]]]]]];rewrite Len in Out;fold z in Out;rewrite Out;
 split;[apply mask_bin;[apply binary_bool|exact L|destruct (divided s r);[exact D|right;reflexivity]]|].
 assert (Guard:allowed_pair s r=(negb (divided s r)||(is_product x&&is_product y))) by
 (unfold allowed_pair;rewrite Av,(left_root _ _ _ _ _ _ _ _ _ IM X),(left_root _ _ _ _ _ _ _ _ _ IM Y);reflexivity).
 rewrite Guard;remember (divided s r) as split eqn:G;assert (SX:source_virtual s r=true->split=true) by (intro H;rewrite G;unfold divided;now rewrite H).
 assert (SY:target_virtual s r=true->split=true) by (intro H;rewrite G;unfold divided;rewrite H,orb_true_r;reflexivity).
 destruct split.
 - cbn [negb orb];destruct (is_product x&&is_product y) eqn:Shape.
   + apply andb_true_iff in Shape as [PX PY];destruct (represent_parts _ _ true _ _ _ _ X SX ltac:(auto)) as [LX RX];destruct (represent_parts _ _ true _ _ _ _ Y SY ltac:(auto)) as [LY RY].
     assert (Lp:forall (flag:bool) (x y:nat),fst (operands_of s true flag x y)=left_code s true flag x) by (intros [];reflexivity).
     assert (Rp:forall (flag:bool) (x y:nat),snd (operands_of s true flag x y)=right_code s flag x y) by (intros [];reflexivity).
     cbv zeta in LX,LY,RX,RY;rewrite Lp in LX,LY;rewrite Rp in RX,RY;
     specialize (Left _ _ (source_physical _ _ _ _ LX) (source_physical _ _ _ _ LY));specialize (Right _ _ (source_physical _ _ _ _ (RX eq_refl)) (source_physical _ _ _ _ (RY eq_refl)));
     rewrite <- (identical_products x y PX PY),<-Left,<-Right;cbn [Nat.b2n];destruct L,D;subst;intuition discriminate.
   + split;[discriminate|intro E;subst y;rewrite andb_diag in Shape;unfold divided in G;
     destruct (source_virtual s r) eqn:A,(target_virtual s r) eqn:B;try discriminate;
     first [apply (virtual_root _ _ _ _ _ _ X eq_refl) in Shape|exfalso;pose proof (virtual_root _ _ _ _ _ _ X eq_refl);congruence|exfalso;pose proof (virtual_root _ _ _ _ _ _ Y eq_refl);congruence]].
 - destruct (represent_parts _ _ false _ _ _ _ X SX ltac:(discriminate)) as [LX _];destruct (represent_parts _ _ false _ _ _ _ Y SY ltac:(discriminate)) as [LY _].
   specialize (Left _ _ (source_physical _ _ _ _ LX) (source_physical _ _ _ _ LY));cbn [negb orb Nat.b2n];rewrite Nat.mul_1_r,Nat.mul_1_l;exact Left.
Qed.
Lemma simple_missing q w text s r:r<q->0<length text->fits w text->word_bank w text s->available s r=false->
 semantics (simple_requests q (length text)) s 273 r=0.
Proof. intros R L Fit W Z;destruct (simple_reads _ _ _ _ _ R L Fit W) as [_ [x [y [_ [_ [E _]]]]]];rewrite E;unfold allowed_pair;now rewrite Z. Qed.
