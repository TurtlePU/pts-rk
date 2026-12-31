From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMStepMark PRAMArrows PRAMMarkIndex
 PRAMWordViews PRAMSourceCode PRAMHeads PRAMDescriptors PRAMRangePort PRAMProbeLevels.
Import ListNotations.

Lemma sub_width s root t j b:width_index s root t->subtree t j=Some b->width_index s (root+j) b.
Proof. intros W Sub k K;pose proof (nodes_at t j) as E;rewrite Sub in E;destruct E as (pre&post&E&J);
 apply (f_equal (@length _)) in E;rewrite !length_app,!nodes_length in E;rewrite <-Nat.add_assoc,W by lia;apply (field_offset ClosedTarget.size _ _ _ _ Sub K). Qed.
Lemma fork_children a b:subtree (ClosedTarget.node prod_tag a b) 1=Some a /\
 subtree (ClosedTarget.node prod_tag a b) (1+ClosedTarget.size a)=Some b.
Proof. cbn [subtree Nat.add];rewrite (proj2 (Nat.ltb_lt 0 _) (MarkedCursor.tree_positive a)),Nat.ltb_irrefl,Nat.sub_diag;split;apply root_subtree. Qed.
Definition lchild x:=2*(x/2+1).
Definition rchild (s:store) x:=2*(x/2+1+s 98 (x/2+1)).
Lemma children_codes rows s x t u:source_base rows s x (ClosedTarget.node prod_tag t u)->
 source_base rows s (lchild x) t /\source_base rows s (rchild s x) u.
Proof. intros [[k [_ E]]|[a [-> [R W]]]];[discriminate|].
 assert (H:2*a/2=a) by (rewrite Nat.mul_comm;apply Nat.div_mul;lia).
 destruct (fork_children t u) as [L B];unfold lchild,rchild;rewrite H;
 pose proof (sub_width _ _ _ _ _ W L) as Left;pose proof (sub_width _ _ _ _ _ W B) as Right;
 rewrite (width_root _ _ _ Left);replace (a+1+ClosedTarget.size t) with (a+(1+ClosedTarget.size t)) by lia;
 split;right;[exists (a+1)|exists (a+(1+ClosedTarget.size t))];split;[reflexivity| |reflexivity|];split;auto;eapply subtree_resident;eassumption.
Qed.
Definition shape_repr rows s (virtual:bool) x y t:=if virtual then exists a b,t=ClosedTarget.node prod_tag a b /\source_base rows s x a /\source_base rows s y b
 else source_base rows s x t.
Definition is_product t:=match t with ClosedTarget.node prod_tag _ _=>true|_=>false end.
Definition decomposition t:=match t with ClosedTarget.node prod_tag a b=>(a,b)|_=>(t,t) end.
Lemma left_root s w top rows sizes virtual x y t:memory_image w top rows sizes s->shape_repr rows s virtual x y t->
 (virtual||(read_word s x 0=?3))=is_product t.
Proof. intros IM P;destruct virtual;[destruct P as (a&b&->&_);reflexivity|cbn [orb] in *].
 pose proof (source_natural w top rows sizes s x t IM P) as [_ B];destruct (B 0 (MarkedCursor.tree_positive t)) as [Z _];rewrite Z,first_token;
 destruct t as [r|j|k|o a b];try destruct o;cbn [is_product root_token token_word];try reflexivity;apply Nat.eqb_neq;lia. Qed.
Definition operands_of (s:store) (split virtual:bool) x y:=if split then if virtual then (x,y) else (lchild x,rchild s x) else (x,y).
Lemma represent_parts rows s split virtual x y t:shape_repr rows s virtual x y t->(virtual=true->split=true)->
 (split=true->is_product t=true)->let codes:=operands_of s split virtual x y in
 source_base rows s (fst codes) (if split then fst (decomposition t) else t) /\(split=true->source_base rows s (snd codes) (snd (decomposition t))).
Proof. intros P Force Valid;destruct virtual,split.
 - destruct P as (a&b&->&A&B);auto.
 - discriminate (Force eq_refl).
 - destruct t as [r|j|k|o a b];try discriminate (Valid eq_refl);destruct o;try discriminate (Valid eq_refl);
   cbn [shape_repr] in P;destruct (children_codes rows s x a b P) as [L R];auto.
 - split;[exact P|discriminate].
Qed.
