From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseSeams SparseViewNames
 RadixScatterNextResolve RadixScatterNextAtlasStream RadixScatterNextMultiPiece RadixScatterNextGeometry RadixScatterNextShared.
From PTSrk.ExplicitPTS.research Require RadixScatterNextLinearTrace RadixScatterNextSeams.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Fixpoint tagged_groups {X:Type} i (groups:list(list X)):list(nat*X):=match groups with []=>[]|xs::tl=>map(pair i)xs++tagged_groups(S i)tl end.
Definition original p:=R.At false p 0 0.
Definition window(x:nat*(nat*nat)):=let '(id,(p,b)):=x in R.At true p b id.
Definition ds f vs:=(0,Segment 0(2^f-1)0)::tagged_groups 1(map A.C.donors vs).
Definition ps k c vs:=map original(seq 0(S c))++map window(tagged_groups 0(map(A.C.windows k)vs)).
Lemma group_count {X} (xss:list(list X)):forall i,length(tagged_groups i xss)=fold_right Nat.add 0(map (@length X)xss).
Proof. induction xss;intros;[reflexivity|cbn[tagged_groups map fold_right];now rewrite length_app,length_map,IHxss]. Qed.
Lemma parent_count k c vs:length(ps k c vs)=A.count k c vs.
Proof. unfold ps,A.count,A.C.total_windows;rewrite length_app,!length_map,length_seq,group_count,map_map;reflexivity. Qed.
Lemma group_member {X:Type} (rs:list(list X)):forall i id x,In(id,x)(tagged_groups i rs)->exists off row,nth_error rs off=Some row /\id=i+off /\In x row.
Proof. induction rs as[|a rs IH];intros i id x M;[contradiction|];cbn[tagged_groups]in M;apply in_app_iff in M as[M|M].
 - apply in_map_iff in M as[y [E J]];injection E as <- <-;exists 0,a;rewrite Nat.add_0_r;auto.
 - destruct(IH _ _ _ M)as [off [row[T[I J]]]];exists(S off),row;cbn[nth_error];split;[exact T|split;[lia|assumption]]. Qed.
Lemma nomination_member f k rs:Forall(fun p=>upper p<2^f)rs->forall p b,In(p,b)(A.C.nominations k rs)->p<2^f /\ b=p/2^k.
Proof. induction 1 as[|r rs V H IH];intros e b M;[contradiction|];cbn [A.C.nominations]in M;destruct(A.C.M.chosen k r rs);[destruct M as[E|M];[injection E as <- <-;auto|apply IH,M]|apply IH,M]. Qed.
Lemma parent_valid f k c vs:c<2^f->length vs<=2^f->Forall(fun v=>extent v<2^f)vs->Forall(R.good f k)(ps k c vs).
Proof. intros C V H;unfold ps;apply Forall_app;split;apply Forall_forall;intros a M;apply in_map_iff in M.
 - destruct M as[p[<- J]];apply in_seq in J;unfold R.good,original;cbn[R.pos R.id R.block R.tag];repeat split;try lia;discriminate.
 - destruct M as[[id[p b]][<- J]];destruct(group_member _ _ _ _ J)as[off[row[T[I IN]]]];rewrite nth_error_map in T.
   destruct(nth_error vs off)as[v|]eqn:E;try discriminate;injection T as <-;rewrite Nat.add_0_l in I;subst off.
   assert(S:id<length vs)by(apply nth_error_Some;congruence). pose proof(proj1(Forall_forall _ _)H v (nth_error_In _ _ E))as Fit.
   pose proof(@A.C.M.prefix_bounds f v 0 Fit)as Lim;assert(U:Forall(fun p=>upper p<2^f)(prefix 0 v))by(eapply Forall_impl;[|exact Lim];intros ? [_ ?];assumption).
   destruct(@nomination_member f k _ U _ _ IN)as[B Q];unfold R.good,window;cbn[R.pos R.id R.block R.tag].
   assert(b<=p)by(rewrite Q;apply Nat.Div0.div_le_upper_bound;pose proof(Nat.pow_nonzero 2 k ltac:(lia));nia);repeat split;auto;lia. Qed.
Lemma piece_sources f xs:Forall(fun r:piece=>fst r<2^f)xs->forall base d,In d(intervals base xs)->source d<2^f.
Proof. induction 1 as[|[s n]v S T IH];intros a d J;[contradiction|];destruct n;cbn[intervals]in J;[apply(IH _ _ J)|destruct J as[<-|J];[exact S|apply(IH _ _ J)]]. Qed.
Lemma groups_all {X:Set}(P:X->Prop)xss:Forall (Forall P) xss -> forall i,Forall(fun ix=>P(snd ix))(tagged_groups i xss).
Proof. induction 1;intro i;[constructor|cbn[tagged_groups];apply Forall_app;split;[rewrite Forall_map;exact H|apply IHForall]]. Qed.
Lemma donor_valid f vs:Forall(fun v=>Forall(fun r:piece=>fst r<2^f)v)vs->Forall(fun gd=>source(snd gd)<2^f)(ds f vs).
Proof. intro Fit;constructor;[cbn;pose proof(Nat.pow_nonzero 2 f ltac:(lia));lia|];apply (@groups_all interval (fun d=>source d<2^f));rewrite Forall_map;eapply Forall_impl;[|exact Fit];intros v Pred;apply Forall_forall;intros d D;eapply piece_sources;[exact Pred|exact D]. Qed.
Definition word {B:Set} bs:=rename sort(@RadixPorts.bits B bs).
Definition image {X B D:Set}(i:X->symbol)(f:B->term symbol D)(t:term X B):=sub_term f(rename i t).
Lemma image_node {X B D:Set}(i:X->symbol)(f:B->term symbol D)x ts:image i f(node x ts)=node(i x)(map(image i f)ts).
Proof. unfold image;cbn [rename sub_term];rewrite map_map;reflexivity. Qed.
Lemma ground_word {B D:Set}(f:B->term symbol D)bs:sub_term f(word bs)=word bs.
Proof. induction bs;[reflexivity|change(node(sort(RadixPorts.Digit a))[sub_term f(word bs)]=node(sort(RadixPorts.Digit a))[word bs]);now rewrite IHbs]. Qed.
Lemma aword {B D:Set}(f:B->term symbol D)bs:image atlas f(A.word bs)=word bs.
Proof. unfold image,A.word;rewrite rename_twice;apply ground_word. Qed.
Lemma rword {B D:Set}(f:B->term symbol D)bs:image render f(R.word bs)=word bs.
Proof. unfold image,R.word;rewrite rename_twice;apply ground_word. Qed.
Definition z {B:Set}:term symbol B:=node(sort RadixPorts.EndKey)[].
Definition cell {B:Set}(x y:term symbol B):=node(sort RadixPorts.Branch)[x;y].
Fixpoint listing {B:Set}(xs:list(term symbol B)):=match xs with []=>z|x::ys=>cell x(listing ys)end.
Lemma alist {X B:Set}(g:X->term symbol B)xs:image atlas g(A.listing xs)=listing(map(image atlas g)xs).
Proof. induction xs;[reflexivity|change(cell(image atlas g a)(image atlas g(A.listing xs))=cell(image atlas g a)(listing(map(image atlas g)xs)));now rewrite IHxs]. Qed.
Lemma rlist {X B:Set}(g:X->term symbol B)xs:image render g(R.listing xs)=listing(map(image render g)xs).
Proof. induction xs;[reflexivity|change(cell(image render g a)(image render g(R.listing xs))=cell(image render g a)(listing(map(image render g)xs)));now rewrite IHxs]. Qed.
Definition tagged {B:Set} f i(x:term symbol B):=node(Datum Tagged)[word(digits f i);x].
Definition src {B:Set} f d:=node(Datum Source)[@word B(digits f(lower d));word(digits f(upper d));word(digits f(source d))].
Definition par {B:Set} tag f p b:=node(Datum(Parent tag))[@word B(digits f p);word(digits f b)].
Definition src_row {B:Set} f(gd:nat*interval):=tagged f(fst gd)(@src B f(snd gd)).
Definition par_row {B:Set} f a:=tagged f(R.id a)(@par B (R.tag a) f(R.pos a)(R.block a)).
Lemma tagged_a {X B:Set}(g:X->term symbol B)f i t:image atlas g(A.tagged f i t)=tagged f i(image atlas g t).
Proof. unfold A.tagged,A.flat;rewrite image_node;cbn[map];now rewrite aword. Qed.
Lemma donor_a {X B:Set}(g:X->term symbol B)f d:image atlas g(A.donor f d)=src f d.
Proof. unfold A.donor,A.cut;rewrite image_node;cbn[map];now rewrite !aword. Qed.
Lemma window_a {X B:Set}(g:X->term symbol B)f x:image atlas g(A.window f x)=par true f(fst x)(snd x).
Proof. unfold A.window,A.cut;rewrite image_node;cbn[map];now rewrite !aword. Qed.
Lemma tagged_map {X Y Z B:Set}(g:Y->term symbol B) f vs i (old:X->term A.symbol Y)(fresh:nat->X->Z)(row:Z->term symbol B):
 (forall i x,image atlas g(A.tagged f i(old x))=row(fresh i x))->
 map(image atlas g)(A.tagged_rows f i(map(map old)vs))=map (fun xy=>row(fresh(fst xy)(snd xy)))(tagged_groups i vs).
Proof. intro F;revert i;induction vs as[|v vs IH];intro i;[reflexivity|]. cbn[map A.tagged_rows tagged_groups];rewrite !map_app,!map_map,IH;f_equal;apply map_ext;intro x;apply F. Qed.
Lemma donor_rows {X B:Set}(g:X->term symbol B)f vs:
 map(image atlas g)(A.donor_list f vs)=map(src_row f)(ds f vs).
Proof. unfold A.donor_list,ds;cbn [map];f_equal.
 - unfold A.virtual;rewrite tagged_a,donor_a;reflexivity.
 - unfold A.raw_donors;rewrite <-(map_map A.C.donors (map (@A.donor X f)) vs).
   transitivity(map(fun xy=>@src_row B f(fst xy,snd xy))(tagged_groups 1(map A.C.donors vs))).
   + apply(@tagged_map interval X (nat*interval) B g f _ 1 (@A.donor X f) (@pair nat interval) (src_row f));intros;rewrite tagged_a,donor_a;reflexivity.
   + apply map_ext;intros [i d];reflexivity. Qed.
Lemma parent_rows {X B:Set}(g:X->term symbol B)k f c vs:
 map(image atlas g)(A.parent_list k f c vs)=map(par_row f)(ps k c vs).
Proof. unfold A.parent_list,ps;rewrite !map_app,!map_map;f_equal.
 - apply map_ext;intro p;unfold A.orig;rewrite tagged_a;unfold A.enc;rewrite image_node;cbn [map];rewrite !aword;reflexivity.
 - unfold A.raw_windows;rewrite <-(map_map (A.C.windows k) (map (@A.window X f)) vs).
   transitivity(map(fun xy=>@par_row B f(window(fst xy,snd xy)))(tagged_groups 0(map(A.C.windows k)vs)));[|apply map_ext;intros [i d];reflexivity].
   apply(@tagged_map (nat*nat) X R.position B g f _ 0 (@A.window X f) (fun i y=>window(i,y)) (par_row f));intros i [x y];rewrite tagged_a,window_a;reflexivity. Qed.
Lemma src_r {X B:Set}(g:X->term symbol B)f x:image render g(R.src_row f x)=src_row f x.
Proof. destruct x;unfold R.src_row,R.bus;rewrite image_node;cbn [map];rewrite image_node;cbn [map];rewrite !rword;reflexivity. Qed.
Lemma par_r {X B:Set}(g:X->term symbol B) f x:image render g(R.par_row f x)=par_row f x.
Proof. unfold R.par_row,R.bus;rewrite image_node;cbn [map];rewrite image_node;cbn [map];rewrite !rword;reflexivity. Qed.
Lemma raw_r {X B:Set}(g:X->term symbol B)k f h c dd pp:
 image render g(R.raw k f h c dd pp)=node(Datum Raw)[listing(map(src_row f)dd);listing(map(par_row f)pp);word(digits f c);word(RadixScatterNextSeams.mask k f);
 word(digits f(2^(k-1)));word(repeat false h);word(repeat true h);word(repeat true h);word(repeat true f)].
Proof. unfold R.raw,R.bus;rewrite image_node;cbn [map];rewrite !rword,!rlist,!map_map;
 assert(D:map(fun x=>image render g(R.src_row f x))dd=map(src_row f)dd)by(apply map_ext;apply src_r);
 assert(Q:map(fun x=>image render g(R.par_row f x))pp=map(par_row f)pp)by(apply map_ext;apply par_r);now rewrite D,Q. Qed.
Definition height j c vs:=A.F.home_width(A.count(S j)c vs).
Definition initial {B:Set} j f c vs(o:term symbol B):=graft atlas(fun _:unit=>node(render(R.Cmd R.Start))[o])(A.start j f c vs(var tt)).
Definition result {B:Set} j f c vs(o:term symbol B):=graft render(fun _:unit=>o)(R.banks(S j)f(height j c vs)c(ds f vs)(ps(S j)c vs)(var tt)).
Definition charge j f c vs:=A.bill j f c vs+R.bill f(height j c vs)(length(ds f vs))(length(ps(S j)c vs)).
Lemma geq {X B D:Set}(i:X->symbol)(f:B->term symbol D)t u:graft i f(equation t u)=equation(image i f t)(image i f u).
Proof. reflexivity. Qed.
Lemma splice {B:Set} j f c vs(o:term symbol B):
 graft atlas(fun _:unit=>node(render(R.Cmd R.Start))[o])(A.ready j f c vs(var tt))=
 graft render(fun _:unit=>o)(equation(R.raw(S j) f(height j c vs)c(ds f vs)(ps(S j)c vs))(R.bus R.Start[var tt])).
Proof. unfold A.ready;rewrite !geq;f_equal.
 unfold A.bus;rewrite image_node;cbn [map];rewrite !aword,!alist,donor_rows,parent_rows,raw_r;unfold height;replace(S j-1)with j by lia;reflexivity. Qed.
Theorem generate {B:Set} j f c vs(o:term symbol B):j<f->Forall(fun v=>extent v<2^f)vs->S(length vs)<=2^f->A.count(S j)c vs<2^f->
 Forall(fun v=>Forall(fun r:piece=>fst r<2^f)v)vs->
 RadixScatterNextLinearTrace.line positive table(initial j f c vs o)(charge j f c vs)(result j f c vs o).
Proof. intros J Fit V Count Sources;unfold initial,result,charge;eapply RadixScatterNextLinearTrace.join.
 - eapply RadixScatterNextLinearTrace.install;[exact apol|exact atlas_hit|apply A.generate;assumption].
 - rewrite splice;eapply RadixScatterNextLinearTrace.install;[exact rpol|exact render_hit|];apply R.render.
   + lia.
   + unfold A.count in Count;lia.
   + apply donor_valid,Sources.
   + apply parent_valid;[unfold A.count in Count;lia|lia|assumption].
   + unfold height,A.F.home_width;rewrite parent_count;eapply Nat.le_trans;[apply Nat.le_succ_diag_r|apply Nat.log2_up_le_pow2;lia]. Qed.
Print Assumptions generate.
Lemma donor_count f vs:length(ds f vs)<=S(piece_count vs).
Proof. unfold ds,piece_count;cbn [length];apply le_n_S;rewrite group_count,map_map;induction vs as[|v vs IH];[reflexivity|];cbn [map fold_right];apply Nat.add_le_mono;[apply cells_per_view|assumption]. Qed.
Lemma parent_bound k c vs:length(ps k c vs)<=S c+piece_count vs.
Proof. rewrite parent_count;unfold A.count,piece_count,A.C.total_windows;apply Nat.add_le_mono_l;induction vs as[|v vs IH];[reflexivity|];cbn [map fold_right];apply Nat.add_le_mono;[apply A.candidates_bounded|assumption]. Qed.
Theorem work_bound j f c vs:A.count(S j)c vs<2^f->
 charge j f c vs<=(69*f+108)*piece_count vs+(7*f+21)*length vs+(38*f+49)*S c+20*f+43.
Proof. intro Fit;unfold charge,R.bill;pose proof(A.work_bound j f c vs)as AA;pose proof(donor_count f vs)as D;pose proof(parent_bound(S j)c vs)as G.
 assert(H:height j c vs<=f)by(unfold height,A.F.home_width;apply Nat.log2_up_le_pow2;lia).
 eapply Nat.le_trans;[apply Nat.add_le_mono;[exact AA|apply Nat.add_le_mono_r;apply Nat.add_le_mono;[apply Nat.mul_le_mono_l;exact D|apply Nat.mul_le_mono;[instantiate(1:=36*f+47);lia|exact G]]]|].
 clear AA D G Fit H;nia. Qed.
Print Assumptions work_bound.
