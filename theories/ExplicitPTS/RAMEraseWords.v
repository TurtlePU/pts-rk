From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParallelFrame RAMParents
  RAMAncestors RAMScopeFields CompactRecords RecordRequests RankLayout RAMEraseRegion Intervals PRAMClosed PRAMClassifier
  ClosedTarget CompactMachine RawIntervals.
Import ListNotations.

Fixpoint shadow x:=match x with
  |leaf (eVar k)=>index k |leaf (eGlobal j)=>symbol j |leaf (eSort r)=>rank r
  |binary ePi a b=>ClosedTarget.node prod_tag (shadow a) (shadow b)
  |ternary eLam a _ b=>ClosedTarget.node lam_tag (shadow a) (shadow b)
  |quaternary eApp _ _ f a=>ClosedTarget.node app_tag (shadow f) (shadow a)
  |quaternary eCast e _ _ _=>shadow e |unary (eUse j) a=>ClosedTarget.node app_tag (symbol j) (shadow a)
  |_=>rank 0 end.
Lemma shadow_code c : lexical_code c -> shadow (proof_node c)=erase c.
Proof. induction c; cbn [lexical_code];intros K;try destruct name;try contradiction;cbn [proof_node shadow erase];intuition congruence. Qed.

Definition packet t : list token := match t with eVar k=>[index_token k]|eGlobal j=>[global_token j]|eSort r=>[rank_token r]
  |ePi=>[binary_token prod_tag]|eLam=>[binary_token lam_tag]|eApp=>[binary_token app_tag]
  |eUse j=>[binary_token app_tag;global_token j]|_=>[] end.
Definition cells_at xs i t:=map (fun tok=>(tok,current_h xs i)) (packet t).
Definition physical_count xs i:=length (region xs (cells_at xs) (RAMEraseRegion.owner xs i) i (RAMFrameLanes.ends xs i-i)).
Definition widths_at xs i t:=match packet t with []=>[]|_::rest=>physical_count xs i::map (fun _=>1) rest end.
Lemma packets_align xs i t:length (cells_at xs i t)=length (widths_at xs i t).
Proof. destruct t;reflexivity. Qed.

Local Ltac solve_shape t K A :=
  unfold typeof in K; destruct t;cbn [top layout fst snd] in K;try discriminate;
  cbn [shape layout snd] in A;
  repeat match goal with H:_ /\ _ |- _=>destruct H end;
  try match goal with H:nil=_::_ |- _=>discriminate H end;
  try match goal with H:_::_=nil |- _=>discriminate H end;
  repeat match goal with H:_::_=_::_ |- _=>injection H;clear H;intros end;try discriminate.
Local Ltac children_facts :=
  repeat match goal with H:situated _ _ _ |- _ => cbn [children_of situated] in H;
    repeat match type of H with _ /\ _=>destruct H as [? H] end;clear H end.
Local Ltac depths E :=
  let rec field j:=first [
    let H:=fresh in pose proof (proj2 (E j ltac:(cbn [children_of length];lia))) as H;
    unfold position,next_h in H;cbn [children_of starts nth increment top Nat.eqb Nat.ltb Nat.b2n] in H;
    first [rewrite H|idtac];field (S j)
   |idtac] in field 0.

Theorem emitted_cells xs x : forall p, framed_region xs->shape x->typeof x=term->RAMPlacement.placed xs p x->
  pruned (cells_at xs) p x=annotated (current_h xs p) (shadow x).
Proof.
  induction x;intros p F A K X;pose proof (children_placed _ _ _ X) as C;
    pose proof (field_levels xs p _ 0 F A X) as E;solve_shape t K A;
    children_facts;cbn [pruned top retained_child gate cells_at packet map shadow annotated Nat.eqb Nat.leb negb List.app under];
    unfold cells_at;cbn [packet map List.app];rewrite ?app_nil_r.
  all: try fold (cells_at xs); try fold (widths_at xs); repeat match goal with
    | IH:forall p, _, V:RAMPlacement.placed _ ?j ?x |- context[pruned _ ?j ?x] =>
       rewrite (IH j F ltac:(assumption) ltac:(congruence) V) end.
  all: depths E; rewrite ?Nat.add_0_r,?Nat.add_1_r;reflexivity.
Qed.
Lemma subtree_count xs p x : framed_region xs->shape x->typeof x=term->RAMPlacement.placed xs p x->
  physical_count xs p=size (shadow x).
Proof.
  intros F A K X;unfold physical_count;rewrite (located_end _ _ _ X);replace (p+nodes x-p) with (nodes x) by lia.
  rewrite (selected _ _ _ _ _ F A X (RAMEraseRegion.owner_le _ _)),Nat.eqb_refl;cbn [gate].
  rewrite (emitted_cells xs x p F A K X),annotated_size;reflexivity.
Qed.
Theorem emitted_widths xs x : forall p,framed_region xs->shape x->typeof x=term->RAMPlacement.placed xs p x->
  pruned (widths_at xs) p x=sizes (shadow x).
Proof.
  induction x;intros p F A K X;pose proof (subtree_count _ _ _ F A K X) as Len;
    pose proof (children_placed _ _ _ X) as C;solve_shape t K A; children_facts;
    cbn [pruned top retained_child gate packet map shadow sizes Nat.eqb Nat.leb negb List.app];
    unfold widths_at;cbn [packet map List.app];rewrite ?app_nil_r,?Len.
  all: try fold (cells_at xs); try fold (widths_at xs); repeat match goal with
    | IH:forall p, _, V:RAMPlacement.placed _ ?j ?x |- context[pruned _ ?j ?x] =>
       rewrite (IH j F ltac:(assumption) ltac:(congruence) V) end;reflexivity.
Qed.
