From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector ClosedTarget CompactMachine CompactScope CompactRecords Framing RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixArgumentMachine.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition bounded {A:Set} b(g h:graph symbol A):=exists d,W.path pos table g d d h /\d<=b.
Lemma fixed {A:Set} d(g h:graph symbol A):W.path pos table g d d h->bounded d g h.
Proof. intro H;exists d;auto. Qed.
Lemma append {A:Set} d b(g h u:graph symbol A):bounded d g h->bounded b h u->bounded(d+b)g u.
Proof. intros [k [R K]][l [S L0]];exists(k+l);split;[eapply W.link;eassumption|lia]. Qed.
Lemma prepend {A:Set} d b(g h u:graph symbol A):W.path pos table g d d h->bounded b h u->bounded(d+b)g u.
Proof. intros H;apply append,fixed,H. Qed.
Lemma weaken {A:Set} a b(g h:graph symbol A):bounded a g h->a<=b->bounded b g h.
Proof. unfold bounded;intros [d [R Fit]]H;exists d;split;auto;lia. Qed.
Lemma skip {A:Set} w src x:T.width_ok src(@RadixOperandForest.drawing A x)->forall i(r vals cs o:term symbol A),
 bounded(budget w src x)(run Skip w i x r vals cs o)(walk r vals cs o).
Proof. intros Fit i r vals cs o;eapply weaken;[apply fixed,discard|now apply(@drop_limit A)]. Qed.
Definition result {A:Set} w src c x:=forall i (r vals:term symbol A) acc cs o,bounded(budget w src x)
 (run ProofTerm w i x r vals(pile w src acc cs)o)
 (walk r(push(drawing w src(L.main c i))vals)(pile w src(L.side c i acc)cs)o).
Lemma loaded s v t:S.scope_tag(s,v)=t->match t with eSort n|eVar n|eGlobal n|eUse n=>number v=n|_=>True end.
Proof. unfold S.scope_tag;cbn [fst snd];destruct(F.tag_of s);cbn [RecordCodec.load_arg];try destruct(number v=?0);intros <-;auto. Qed.
Lemma canon src v n:length v=src->number v=n->digits src n=v.
Proof. intros <- <-;apply O.canon. Qed.
Lemma geometry x:O.Bounds.nodes x=CompactRecords.nodes(logical x). Proof. reflexivity. Qed.
Lemma proof_size x c:logical x=CompactRecords.proof_node c->O.Bounds.nodes x=L.proof_size c.
Proof. unfold O.Bounds.nodes,L.proof_size;now intros ->. Qed.
Lemma raw_size x t:logical x=CompactRecords.raw_node t->O.Bounds.nodes x=L.raw_size t.
Proof. unfold O.Bounds.nodes,L.raw_size;now intros ->. Qed.
Lemma lib_size x f:logical x=CompactRecords.library_node f->O.Bounds.nodes x=L.lib_size f.
Proof. unfold O.Bounds.nodes,L.lib_size;now intros ->. Qed.
Ltac call H i acc:=eapply append;[apply (H i _ _ acc _ _)|].
Ltac skip_node x src:=eapply append;[apply (@skip _ _ src x);assumption|].
Ltac children_width Wd:=
 cbn [RadixOperandForest.drawing]in Wd;apply T.width_make in Wd as [WordLength Kids];
 repeat match goal with Wd:Forall _ (_::_)|-_=>let K:=fresh "Kid" in let Rest:=fresh "Tail" in apply Forall_cons_iff in Wd as [K Rest] end.
Ltac launch Tag:=
 eapply weaken;
 [eapply prepend;[apply enter|];
 cbn [O.tagid O.degree arg children];match type of Tag with S.scope_tag(?s,?v)=_=>rewrite <-(@prog_load _ s v _),Tag end;cbn [program generate jobs fold_right]
 |].
Ltac total_budget:=
 unfold budget,O.Bounds.nodes in *;cbn [logical CompactRecords.nodes]in *;rewrite ?Nat.mul_succ_r,?Nat.mul_1_r;
 repeat rewrite Nat.mul_add_distr_l;lia.
Theorem proof {A:Set} w src c:forall x,logical x=CompactRecords.proof_node c->
 T.width_ok src(@RadixOperandForest.drawing A x)->L.legal c->@result A w src c x.
Proof.
 induction c as [nm|n|l IHl r IHr|l IHl ty r IHr|a b l IHl r IHr|l IHl r IHr lpath rpath|n r IHr];
 intros x Shape Wd L0;unfold result;intros i rest vals acc cs o.
 - destruct nm as [r|g|j|op l r];cbn [L.legal]in L0;try contradiction;
   destruct x as [s bs|s bs x|s bs x y|s bs x y z|s bs x y z u];cbn [logical CompactRecords.proof_node]in Shape;try discriminate;injection Shape as Tag;
   children_width Wd.
   all:launch Tag.
   all:try solve[cbn [L.main L.side L.head drawing item];rewrite(@canon _ _ _ WordLength (@loaded _ _ _ Tag));apply fixed,W.idle]. all:total_budget.
 - destruct x as [s bs|s bs x|s bs x y|s bs x y z|s bs x y z u];cbn [logical CompactRecords.proof_node]in Shape;try discriminate;injection Shape as Tag;children_width Wd.
   launch Tag;[cbn [L.main L.side drawing item];rewrite(@canon _ _ _ WordLength (@loaded _ _ _ Tag));apply fixed,W.idle|total_budget].
 - destruct x as [s bs|s bs x|s bs x y|s bs x y z|s bs x y z u];cbn [logical CompactRecords.proof_node]in Shape;try discriminate;injection Shape as Tag LX RY;children_width Wd.
   cbn [L.legal]in L0;destruct L0 as [LL LR].
   specialize(IHl x LX ltac:(assumption)LL);specialize(IHr y RY ltac:(assumption)LR).
   launch Tag.
   + rewrite (@proof_size x l LX);eapply prepend;[apply erased|].
     call IHl (S i) acc. call IHr (S i+L.proof_size l) (L.side l (S i)acc).
     apply fixed,combine.
   + total_budget.
 - destruct x as [s bs|s bs x|s bs x y|s bs x tyx y|s bs x y z u];cbn [logical CompactRecords.proof_node]in Shape;try discriminate;injection Shape as Tag LX ET RY;children_width Wd.
   cbn [L.legal]in L0;destruct L0 as [LL LR];specialize(IHl x LX ltac:(assumption)LL);specialize(IHr y RY ltac:(assumption)LR).
   launch Tag.
   + rewrite (@proof_size x l LX),(@raw_size tyx ty ET);eapply prepend;[apply erased|].
     call IHl (S i) acc. skip_node tyx src. call IHr (S i+L.proof_size l+L.raw_size ty) (L.side l (S i)acc).
     apply fixed,combine.
   + total_budget.
 - destruct x as [s bs|s bs x|s bs x y|s bs x y z|s bs ax bx x y];cbn [logical CompactRecords.proof_node]in Shape;try discriminate;injection Shape as Tag EA EB LX RY;children_width Wd.
   cbn [L.legal]in L0;destruct L0 as [LL LR];specialize(IHl x LX ltac:(assumption)LL);specialize(IHr y RY ltac:(assumption)LR).
   launch Tag.
   + rewrite (@raw_size ax a EA),(@raw_size bx b EB),(@proof_size x l LX);eapply prepend;[apply erased|].
     skip_node ax src. skip_node bx src. call IHl (S i+L.raw_size a+L.raw_size b) acc.
     call IHr (S i+L.raw_size a+L.raw_size b+L.proof_size l) (L.side l (S i+L.raw_size a+L.raw_size b)acc).
     apply fixed,combine.
   + total_budget.
 - destruct x as [s bs|s bs x|s bs x y|s bs x y z|s bs x y ax bx];cbn [logical CompactRecords.proof_node]in Shape;try discriminate;injection Shape as Tag LX RY EA EB;children_width Wd.
   cbn [L.legal]in L0;destruct L0 as [LL LR];specialize(IHl x LX ltac:(assumption)LL);specialize(IHr y RY ltac:(assumption)LR).
   launch Tag.
   + rewrite (@proof_size x l LX);eapply prepend;[apply erased|].
     call IHl (S i) acc. call IHr (S i+L.proof_size l) (L.side l(S i)acc). skip_node ax src. skip_node bx src.
     apply fixed,alias.
   + total_budget.
 - destruct x as [s bs|s bs x|s bs x y|s bs x y z|s bs x y z u];cbn [logical CompactRecords.proof_node]in Shape;try discriminate;injection Shape as Tag RX;children_width Wd.
   specialize(IHr x RX ltac:(assumption)L0);launch Tag.
   + call IHr (S i) acc. cbn [L.main L.side drawing item];rewrite(@canon _ _ _ WordLength(@loaded _ _ _ Tag));apply fixed,use.
   + total_budget.
Qed.
Print Assumptions proof.
Definition saved {A:Set} w src f x:=forall i (r vals:term symbol A) acc cs o,bounded(budget w src x)
 (run File w i x r vals(pile w src acc cs)o)(walk r vals(pile w src(L.roots f i acc)cs)o).
Theorem file {A:Set} w src f:forall x,logical x=CompactRecords.library_node f->
 T.width_ok src(@RadixOperandForest.drawing A x)->L.legal_file f->@saved A w src f x.
Proof. induction f as [|prev IH pr ty];intros x Shape Wd Legal;unfold saved;intros i rest vals acc cs o.
 - destruct x as [s bs|s bs x|s bs x y|s bs x y z|s bs x y z u];cbn [logical CompactRecords.library_node]in Shape;try discriminate;injection Shape as Tag;children_width Wd;launch Tag.
   + eapply prepend;[apply erase_id|apply fixed,erased].
   + total_budget.
 - destruct x as [s bs|s bs x|s bs x y|s bs old child st|s bs x y z u];cbn [logical CompactRecords.library_node]in Shape;try discriminate;injection Shape as Tag Prev Code Ty;children_width Wd.
   cbn [L.legal_file]in Legal;destruct Legal as [LC LP];specialize(IH old Prev ltac:(assumption)LP);
   pose proof(@proof A w src pr child Code ltac:(assumption)LC)as Pr.
   launch Tag.
   + rewrite (@lib_size old prev Prev),(@proof_size child pr Code);eapply prepend;[apply erase_id|];eapply prepend;[apply erased|].
     call IH (S i) acc. call Pr (S i+L.lib_size prev) (L.roots prev(S i)acc). skip_node st src. apply fixed,save.
   + total_budget.
Qed.
Definition initial {A:Set} w x(o:term symbol A):=run File w 0 x(c End[])(c Nil[])(c Nil[])o.
Definition out {A:Set} w src f(o:term symbol A):=equation(c Result[c Nil[];pile w src(L.roots f 0 [])(c Nil[])])o.
Theorem compile {A:Set} w src x f(o:term symbol A):logical x=CompactRecords.library_node f->
 T.width_ok src(@RadixOperandForest.drawing A x)->scoped_file f=true->bounded(budget w src x+1)(initial w x o)(out w src f o).
Proof. intros Eq Width Scope;eapply append;[apply (@file A w src f x Eq Width(L.file_legal f Scope)0 _ _ [] _ o)|apply fixed,W.one,W.firing;reflexivity]. Qed.
Print Assumptions compile.
