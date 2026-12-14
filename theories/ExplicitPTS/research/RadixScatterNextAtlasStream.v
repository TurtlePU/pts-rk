From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Sorted Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseSeams SparseViewNames RadixScatterNextResolve.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** The public operand-to-atlas wire uses only ordinary sort data agents.
    Views and pieces are ordered cons lists: Branch(head,tail), ending in an
    EndKey. Each entry is Single(source,length), two private fixed-width
    LSB-first bit lists. Empty views and zero-length pieces are represented.
    The synthetic original view used by the lookup is absent from this wire. *)
Definition stop {A:Set}:term RadixPorts.symbol A:=node RadixPorts.EndKey[].
Definition cons_ {A:Set}(x xs:term RadixPorts.symbol A):=node RadixPorts.Branch[x;xs].
Definition field {A:Set} f n:term RadixPorts.symbol A:=RadixPorts.bits(digits f n).
Definition entry {A:Set} f(p:piece):term RadixPorts.symbol A:=node RadixPorts.Single[field f(fst p);field f(snd p)].
Fixpoint view_wire {A:Set} f(v:view):term RadixPorts.symbol A:=match v with []=>stop|x::xs=>cons_(entry f x)(view_wire f xs)end.
Fixpoint atlas_wire {A:Set} f(vs:list view):term RadixPorts.symbol A:=match vs with []=>stop|v::tl=>cons_(view_wire f v)(atlas_wire f tl)end.
Lemma bit_size {A:Set} bs:agents(@RadixPorts.bits A bs)=S(length bs).
Proof. induction bs;[reflexivity|cbn [RadixPorts.bits agents length map fold_right];rewrite Nat.add_0_r,IHbs;reflexivity]. Qed.
Lemma view_size {A:Set} f v:agents(@view_wire A f v)=1+(2*f+4)*length v.
Proof. induction v as [|[s n]v IH];[cbn;lia|]. cbn [view_wire cons_ entry agents fold_right map fst snd length];unfold field in *;rewrite !bit_size,!digits_length,IH;lia. Qed.
Theorem atlas_size {A:Set} f vs:agents(@atlas_wire A f vs)=1+2*length vs+(2*f+4)*SparseViewNames.piece_count vs.
Proof. unfold SparseViewNames.piece_count;induction vs;[cbn;lia|]. cbn [atlas_wire cons_ agents fold_right map length];rewrite view_size,IHvs,Nat.mul_add_distr_l;lia. Qed.

(** The prefix pass retains the last endpoint of every input piece, so a
    zero-length input can still nominate a seam at the boundary it records. *)
Fixpoint prefix (pos:nat)(v:view):list interval:=match v with []=>[]|(src,n)::tl=>Segment pos(pos+n)src::prefix(pos+n)tl end.
Definition live p:=lower p<?upper p.
Lemma writes v:forall pos,filter live(prefix pos v)=intervals pos v.
Proof. induction v as [|[s [|n]] v IH];intro;[reflexivity| |];cbn [prefix filter intervals live lower upper].
 - unfold live at 1;cbn [lower upper];rewrite Nat.add_0_r,Nat.ltb_irrefl;apply IH.
 - unfold live at 1;cbn [lower upper];rewrite (proj2(Nat.ltb_lt pos(pos+S n))ltac:(lia));f_equal;apply IH.
Qed.
Fixpoint inner_ends(rs:list interval):list nat:=match rs with []=>[]|x::tl=>match tl with []=>[]|_=>upper x::inner_ends tl end end.
Lemma endpoints v:forall pos,inner_ends(prefix pos v)=seams pos(widths v).
Proof. induction v as [|[s n]v IH];intro pos;[reflexivity|];destruct v as [|[t m]v];[reflexivity|].
 change (pos+n::inner_ends(prefix(pos+n)((t,m)::v))=pos+n::seams(pos+n)(widths((t,m)::v)));f_equal;apply IH. Qed.
Lemma ordered_seams ns:forall i,StronglySorted Nat.le(seams i ns).
Proof. induction ns as [|a ns IH];intro i;[constructor|];destruct ns as [|b ns];[constructor|].
 change(StronglySorted Nat.le(i+a::seams(i+a)(b::ns)));constructor;[apply IH|apply Forall_forall;intros x I;apply(seams_lower _ _ _ I)]. Qed.
Definition nominated w rs:=map(fun p=>p/w)(filter(fun p=>negb(p mod w=?0))(inner_ends rs)).
Lemma ordered_blocks v i w:StronglySorted Nat.le(nominated w(prefix i v)).
Proof. unfold nominated;rewrite endpoints;induction(ordered_seams(widths v)i)as [|a xs Ord IH Low];[constructor|]. cbn [filter]. destruct(negb(a mod w=?0));[cbn[map];constructor;[assumption|]|assumption].
 apply Forall_forall;intros z Z;apply in_map_iff in Z as [k [<- M]];apply filter_In in M as [K _];apply Nat.Div0.div_le_mono;exact(proj1(Forall_forall _ _)Low _ K).
Qed.
Definition push_unique x acc:=match acc with []=>[x]|y::_=>if x=?y then acc else x::acc end.
Fixpoint compress xs:=match xs with []=>[]|x::tl=>push_unique x(compress tl)end.
Lemma one_head xs x:hd_error(compress(x::xs))=Some x.
Proof. cbn [compress push_unique];destruct(compress xs)as[|y ys];[reflexivity|];unfold push_unique;destruct(Nat.eqb_spec x y);subst;reflexivity. Qed.
Lemma compress_sorted xs:StronglySorted Nat.le xs->compress xs=nodup Nat.eq_dec xs.
Proof. induction 1 as [|x xs Ord IH Low];[reflexivity|];cbn [compress nodup];destruct xs as[|a xs];[reflexivity|].
 pose proof(one_head xs a)as Hd;destruct(compress(a::xs))as[|y ys]eqn:H;[discriminate|];injection Hd as ->.
 cbn [push_unique];rewrite <-IH. destruct(in_dec Nat.eq_dec x(a::xs))as[I|N].
 - assert(x=a)by(inversion Low as[|? ? First Tail];inversion Ord as[|? ? _ Upper];destruct I as [<-|I];[reflexivity|pose proof(proj1(Forall_forall _ _)Upper _ I);lia]);subst;now rewrite Nat.eqb_refl.
 - destruct(Nat.eqb_spec x a);[subst;exfalso;apply N;now left|reflexivity].
Qed.
Theorem actual_nominations v i w:compress(nominated w(prefix i v))=crossing_blocks i(widths v)w.
Proof. rewrite compress_sorted by apply ordered_blocks;unfold nominated,crossing_blocks;now rewrite endpoints. Qed.
Print Assumptions atlas_size.
Print Assumptions actual_nominations.
