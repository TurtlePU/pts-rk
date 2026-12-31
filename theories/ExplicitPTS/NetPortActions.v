From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetNativeRules NetNativeReturns NetPortSymbols NetPortNative NetPortDrawing RAMPortGraph RAMPortAlgebra RAMSourceContexts.
Import ListNotations.
Set Universe Polymorphism.
Lemma principal {A}(f:nat->term symbol A)t h ch:inspect t=Some(h,ch)->cell f t=node(Data h)(map(cell f)ch) /\length ch=arity h.
Proof. destruct t;cbn [inspect];intro G;try discriminate;inversion G;split;reflexivity. Qed.
Lemma used rhs n i:Permutation(flat_map wires(roots rhs))(seq 0 n)->In i(flat_map wires(roots rhs))->i<n.
Proof. intros P I;apply(Permutation_in _ P)in I;apply in_seq in I;lia. Qed.
Lemma slot {A} (f:tree->A) base xs o i:i<length xs->nth i(map f xs++[o])base=f(nth i xs Nil).
Proof. intro I;rewrite app_nth1 by(now rewrite length_map);replace(nth i(map f xs)base)with(nth i(map f xs)(f Nil))by(apply nth_indep;now rewrite length_map);apply map_nth. Qed.
Lemma last_slot {A} (xs:list A)o d:nth(length xs)(xs++[o])d=o. Proof. now rewrite app_nth2,Nat.sub_diag by lia. Qed.
Lemma swapped {A} (xs ys:list A) d i:i<length xs+length ys->nth(if i<?length xs then length ys+i else i-length xs)(ys++xs)d=nth i(xs++ys)d.
Proof. intro H;destruct(i<?length xs)eqn:C;[apply Nat.ltb_lt in C;rewrite app_nth2 by lia;rewrite app_nth1 by lia;f_equal;lia|apply Nat.ltb_ge in C;rewrite app_nth1 by lia;now rewrite app_nth2 by lia]. Qed.
Lemma fill_line {A} (f:nat->term symbol A) base env rhs o:Permutation(flat_map wires(roots rhs))(seq 0(length env))->
 sub_graph(load base(map(cell f)env++[o]))(drawing var rhs(var(length env)))=drawing f(instantiate env rhs)o.
Proof. intro P;rewrite sub_draw,draw_plug;cbn [sub_term];unfold load;
 assert(B:nth(length env)(map(cell f)env++[o])base=o)by(replace(length env)with(length(map(cell f)env))at 1 by(now rewrite length_map);apply last_slot);
 rewrite B;apply draw_agree;intros i I;apply slot;eapply used;eassumption. Qed.
Lemma fill_flip {A} (f:nat->term symbol A) base xs ys rhs o:Permutation(flat_map wires(roots rhs))(seq 0(length xs+length ys))->
 sub_graph(load base(map(cell f)(ys++xs)++[o]))(drawing(exchange(length xs)(length ys))rhs(var(length ys+length xs)))=drawing f(instantiate(xs++ys)rhs)o.
Proof. intro P;rewrite sub_draw,draw_plug;cbn [sub_term];unfold load;
 assert(B:nth(length ys+length xs)(map(cell f)(ys++xs)++[o])base=o)by(replace(length ys+length xs)with(length(map(cell f)(ys++xs)))at 1 by(now rewrite length_map,length_app);apply last_slot);
 rewrite B;apply draw_agree;intros i I;unfold exchange;cbn [sub_term];pose proof(used _ _ _ P I)as N;rewrite slot by(rewrite length_app;destruct(i<?length xs)eqn:C;[apply Nat.ltb_lt in C|apply Nat.ltb_ge in C];lia);now rewrite swapped. Qed.
Theorem job_pair {A}(f:nat->term symbol A)c t xs o h ch:inspect t=Some(h,ch)->length xs=registers c->
 encounter NetPortNative.positive NetPortNative.table(cell f t)(node(Job c)(map(cell f)xs++[o]))=option_map(fun q=>drawing f q o)(invoke c t xs).
Proof. intros H X;destruct(principal f _ _ _ H)as [Head Length];rewrite Head,(job_exact _ _ _ _ _ H X);cbn [encounter NetPortNative.positive NetPortNative.table];destruct(job_rule c h)as [rhs|]eqn:R;[|reflexivity];cbn [option_map];f_equal;
 rewrite app_assoc,<-map_app;replace(arity h+registers c)with(length(ch++xs))by(rewrite length_app;lia);apply fill_line;rewrite length_app,Length,X;exact(proj1(job_integrity _ _ _ R)). Qed.
Lemma native_frame k n:return_rule(frame(label k)(links 0(cells(label k))))n=return_rule k n.
Proof. rewrite <-skeleton_id;unfold return_rule;now rewrite shape_again,shape_slots. Qed.
Theorem post_pair {A}(f:nat->term symbol A)k xs o:length xs<=2->
 encounter NetPortNative.positive NetPortNative.table(node(Reply(count_of(length xs)))(map(cell f)xs))(node(Post(label k))(map(cell f)(post_slots k)++[o]))=option_map(fun q=>drawing f q o)(unary_return k xs).
Proof. intro N;cbn [encounter NetPortNative.positive NetPortNative.table];rewrite count_exact by exact N;rewrite native_frame,(return_exact _ _ N);destruct(return_rule k(length xs))as [rhs|]eqn:R;[|reflexivity];cbn [option_map];f_equal;
 rewrite app_assoc,<-map_app,<-count_fields;apply fill_flip;exact(proj1(return_integrity _ _ _ N R)). Qed.
Theorem left_pair {A}(f:nat->term symbol A)k xs o r:length xs<=2->
 encounter NetPortNative.positive NetPortNative.table(node(Reply(count_of(length xs)))(map(cell f)xs))(node(JoinLeft k)[r;o])=Some(equation r(node(JoinRight k(count_of(length xs)))(map(cell f)xs++[o]))).
Proof. intro N;cbn [encounter NetPortNative.positive NetPortNative.table];rewrite count_exact by exact N;cbn [option_map sub_graph sub_term];unfold load;rewrite map_app,map_map;cbn [map sub_term];
 set(base:=node(Reply(count_of(length xs)))(map(cell f)xs));set(vals:=map(cell f)xs);replace(length xs)with(length vals)by(unfold vals;now rewrite length_map);
 rewrite app_nth2 by lia;rewrite app_nth2 by lia;rewrite Nat.sub_diag;replace(S(length vals)-length vals)with 1 by lia;cbn [nth];f_equal;f_equal;f_equal;apply f_equal2;[|reflexivity];apply RAMSourceContexts.lookup_seq. Qed.
Theorem right_pair {A}(f:nat->term symbol A)k xs ys o:length xs<=2->length ys<=2->
 encounter NetPortNative.positive NetPortNative.table(node(Reply(count_of(length ys)))(map(cell f)ys))(node(JoinRight k(count_of(length xs)))(map(cell f)xs++[o]))=
 option_map(fun q=>drawing f q o)(option_map Done(NetExchange.finish2 k xs ys)).
Proof. intros L R;cbn [encounter NetPortNative.positive NetPortNative.table];rewrite !count_exact by assumption;rewrite(join_exact _ _ _ L R);destruct(join_rule k(length xs)(length ys))as [rhs|]eqn:Eq;[|reflexivity];cbn [option_map];f_equal;
 rewrite app_assoc,<-map_app;apply fill_flip;exact(proj1(join_integrity _ _ _ _ L R Eq)). Qed.
