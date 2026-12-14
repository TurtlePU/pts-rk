From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactMachine CompactRecords RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes Framing Intervals.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOrdinaryForest.
From PTSrk.ExplicitPTS.research Require RadixArgumentLayout RadixOrdinaryBudget RadixArgumentSites.
Import ListNotations.
Set Implicit Arguments.
Lemma shared_tag xs p x y:placed xs p x->placed xs p y->top x=top y.
Proof. intros X Y;pose proof(located_head _ _ _ X)as E;rewrite(located_head _ _ _ Y)in E;congruence. Qed.
Lemma raw_identical t:forall xs p k,placed xs p(raw_node t)->placed xs p k->shape k->k=raw_node t.
Proof. induction t as[n|n|n|op l IHl r IHr];intros xs p k X Y Form;pose proof(shared_tag X Y)as Tag;
 try destruct op;destruct k;cbn [raw_node top]in Tag;subst t;cbn [shape layout snd]in Form;try solve[intuition discriminate|reflexivity].
 all:pose proof(children_placed _ _ _ X)as B;pose proof(children_placed _ _ _ Y)as C;
 cbn[raw_node children_of situated]in B,C;destruct B as[Bl[Br _]],C as[Cl[Cr _]];
 assert(E:k1=raw_node l)by(eapply IHl;[exact Bl|exact Cl|tauto]);subst k1;cbn [raw_node];f_equal;eapply IHr;[exact Br|exact Cr|tauto]. Qed.
Lemma cover x:forall i p,i<=p<i+count x->exists y,below x i y p.
Proof. induction x;intros i p R;destruct(Nat.eq_dec i p)as[<-|Ne];try solve[eexists;apply here].
 all:unfold count in R;cbn [logical nodes]in R;fold count in R;try lia.
 Ltac take_child p ih off kid := let K:=fresh "Limit" in destruct(lt_dec p(off+count kid))as[K|K];[let Z:=fresh in destruct(ih off p ltac:(lia))as[y Z];exists y;eapply under with(y:=kid)(j:=off);[cbn[components];simpl;tauto|exact Z]|].
 - take_child p IHx (S i) x. unfold count in *;lia.
 - take_child p IHx1 (S i) x1. take_child p IHx2 (S i+count x1) x2. unfold count in *;lia.
 - take_child p IHx1 (S i) x1. take_child p IHx2 (S i+count x1) x2. take_child p IHx3 (S i+count x1+count x2) x3. unfold count in *;lia.
 - take_child p IHx1 (S i) x1. take_child p IHx2 (S i+count x1) x2. take_child p IHx3 (S i+count x1+count x2) x3. take_child p IHx4 (S i+count x1+count x2+count x3) x4. unfold count in *;lia.
Qed.
Lemma below_placed xs x i y j:below x i y j->placed xs i(logical x)->placed xs j(logical y).
Proof. induction 1;intro Loc;auto;apply IHbelow;pose proof(children_placed _ _ _ Loc)as C;
 destruct x;cbn [components]in H;cbn[logical children_of situated]in C;repeat destruct H as[E|H];try contradiction;injection E as <- <-;unfold count;tauto. Qed.
Lemma below_shape x i y j:below x i y j->shape(logical x)->shape(logical y).
Proof. induction 1;intro Form;auto;apply IHbelow;destruct x;cbn [components]in H;cbn[logical shape]in Form;repeat destruct H as[E|H];try contradiction;injection E as <- <-;unfold count;tauto. Qed.
Theorem placed_expr xs x lib p t:logical x=library_node lib->placed xs 0(logical x)->p<count x->placed xs p(raw_node t)->exists slot,
 In(p,slot)(RadixArgumentLayout.locate(project x 0)0)/\nth_error(RadixInternBank.roots(RadixArgumentLayout.term(project x 0)))slot=Some(AdaptiveMarker.embed t).
Proof. intros Eq File Range Raw;destruct(@cover x 0 p ltac:(lia))as[y Y];eapply ordinary_address;[exact Y|];exact(@raw_identical t xs p(logical y)Raw(below_placed Y File)(below_shape Y(eq_rect_r shape(proj2(file_form lib))Eq))). Qed.
Print Assumptions placed_expr.
