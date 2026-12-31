From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetNativeRules NetPortSymbols NetPortNative RAMPortGraph RAMPortAlgebra.
Import ListNotations.
Set Universe Polymorphism.
Lemma sub_cell {A B} t (f:nat->term symbol A)(g:A->term symbol B):sub_term g(cell f t)=cell(fun i=>sub_term g(f i))t.
Proof. induction t;cbn [cell sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma raised_cell {A}(f:nat->term symbol A)t:raise(cell f t)=cell(fun i=>raise(f i))t. Proof. apply sub_cell. Qed.
Lemma cell_agree {A} t(f g:nat->term symbol A):(forall i,In i(wires t)->f i=g i)->cell f t=cell g t.
Proof. induction t;intro H;cbn [cell];try(apply H;now left);try reflexivity;cbn [wires] in H;
 repeat match goal with J:(forall i,In i(wires ?x)->_)->_ |-context[cell f ?x]=>rewrite J by(intros i I;apply H;repeat rewrite in_app_iff;tauto)end;reflexivity. Qed.
Lemma fields_agree {A}(xs:list tree)(f g:nat->term symbol A):(forall i,In i(flat_map wires xs)->f i=g i)->map(cell f)xs=map(cell g)xs.
Proof. intros H;apply map_ext_in;intros x I;apply cell_agree;intros i J;apply H,in_flat_map;exists x;auto. Qed.
Lemma draw_agree {A} t (f g:nat->term symbol A)o:(forall i,In i(flat_map wires(roots t))->f i=g i)->drawing f t o=drawing g t o.
Proof. revert A f g o;induction t as [xs|c x xs|k n IH|k l L r R|k xs r IH];intros A f g o H;cbn [roots] in H;rewrite ?flat_map_app in H;cbn [drawing].
 - now rewrite(fields_agree xs f g H).
 - cbn [flat_map] in H;rewrite(cell_agree x f g ltac:(eauto using in_or_app)),(fields_agree xs f g ltac:(eauto using in_or_app));reflexivity.
 - rewrite(fields_agree(post_slots k)f g ltac:(eauto using in_or_app));apply IH;eauto using in_or_app.
 - f_equal;f_equal;[apply L|apply R];intros i I;f_equal;eauto using in_or_app.
 - rewrite(fields_agree xs f g ltac:(eauto using in_or_app));apply IH;eauto using in_or_app. Qed.
Lemma draw_ext {A} t (f g:nat->term symbol A)o:(forall i,f i=g i)->drawing f t o=drawing g t o. Proof. intro H;apply draw_agree;auto. Qed.
Lemma map_sub {A B} xs(f:nat->term symbol A)(g:A->term symbol B):map(sub_term g)(map(cell f)xs)=map(cell(fun i=>sub_term g(f i)))xs.
Proof. rewrite map_map;apply map_ext;intro x;apply sub_cell. Qed.
Lemma sub_draw {A B} t (f:nat->term symbol A)(g:A->term symbol B)o:sub_graph g(drawing f t o)=drawing(fun i=>sub_term g(f i))t(sub_term g o).
Proof. revert A B f g o;induction t as [xs|c x xs|k n IH|k l L r R|k xs r IH];intros A B f g o;cbn [drawing sub_graph sub_term];rewrite ?sub_cell,?map_app,?map_sub;try reflexivity.
 - rewrite IH;cbn [sub_term];rewrite map_app,map_sub;reflexivity.
 - rewrite L,R;cbn [sub_term map up];rewrite raised;f_equal;f_equal;apply draw_ext;intros;apply raised.
 - rewrite IH;cbn [sub_term];rewrite map_app,map_sub;reflexivity. Qed.
Lemma cell_plug {A} t env(f:nat->term symbol A):cell f(plug env t)=cell(fun i=>cell f(nth i env Nil))t.
Proof. induction t;cbn [plug cell];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma map_plug {A} xs env(f:nat->term symbol A):map(cell f)(map(plug env)xs)=map(cell(fun i=>cell f(nth i env Nil)))xs.
Proof. rewrite map_map;apply map_ext;intro x;apply cell_plug. Qed.
Lemma slots_mapped k f:post_slots(post_map f k)=map f(post_slots k). Proof. now destruct k. Qed.
Lemma same_label k f:label(post_map f k)=label k. Proof. now destruct k. Qed.
Lemma draw_plug {A} t env(f:nat->term symbol A)o:drawing f(instantiate env t)o=drawing(fun i=>cell f(nth i env Nil))t o.
Proof. revert A f o;induction t as [xs|c x xs|k n IH|k l L r R|k xs r IH];intros A f o;cbn [drawing instantiate];rewrite ?length_map,?map_plug,?cell_plug;try reflexivity.
 - rewrite IH,slots_mapped,map_plug,same_label;reflexivity.
 - rewrite L,R;f_equal;f_equal;apply draw_ext;intro i;symmetry;apply raised_cell.
 - rewrite IH;reflexivity. Qed.
