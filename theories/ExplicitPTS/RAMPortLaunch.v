From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetPortActions PRAMPortData PRAMGeneratorMachine PRAMWireControl PRAMGeneratorRules RAMGeneratorBridge RAMPortGraph RAMPortAlgebra RAMPortGenerator RAMPortInstruction.
Import ListNotations.
Set Universe Polymorphism.
Lemma code_fixed {A:Set}(f g:nat->term symbol A)p:code f p=code g p.
Proof. induction p as [op|p L q R|p L q R];[destruct op| | ];cbn[code];rewrite ?L,?R;try reflexivity;f_equal;f_equal;apply PRAMPortData.agreement;rewrite binary_values;contradiction. Qed.
Lemma code_sub {A B:Set}(f:nat->term symbol A)(g:A->term symbol B)p:sub_term g(code f p)=code(fun j=>sub_term g(f j))p.
Proof. induction p as [op|p L q R|p L q R];[destruct op| | ];cbn[code sub_term map];rewrite ?L,?R;try reflexivity;f_equal;f_equal;apply PRAMPortData.mapped. Qed.
Lemma datum_sub {A B:Set}(f:nat->term symbol A)(g:A->term symbol B)x:sub_term g(datum f x)=datum(fun j=>sub_term g(f j))x. Proof. apply PRAMPortData.mapped. Qed.
Lemma put_data {A:Set}(f:nat->term symbol A)env x:datum f(plug env x)=datum(fun j=>datum f(nth j env Nil))x. Proof. apply PRAMPortData.glued. Qed.
Lemma demand_sub {A B:Set}(g:A->term symbol B)c x xs o:sub_graph g(demand c x xs o)=demand c(sub_term g x)(map(sub_term g)xs)(sub_term g o).
Proof. unfold demand;cbn [sub_graph sub_term];rewrite map_app;reflexivity. Qed.
Lemma invoke_sub {A B:Set}(g:A->term symbol B)p x o:sub_graph g(invoke p x o)=invoke p(sub_term g x)(sub_term g o).
Proof. destruct p;reflexivity. Qed.
Lemma start_sub {A B:Set}(f:nat->term symbol A)(g:A->term symbol B)n xs o:
 sub_graph g(start f n xs o)=start(fun j=>sub_term g(f j))n xs(sub_term g o).
Proof. destruct n;destruct xs as [|x [|y [|b [|z zs]]]];try reflexivity;cbn [start];try rewrite demand_sub;try rewrite invoke_sub;
 try match goal with op:opcode|-_=>destruct op end;cbn [RAMPortGenerator.scalar_start RAMPortGenerator.value sub_graph sub_term map];rewrite ?datum_sub,?code_sub;reflexivity. Qed.
Lemma start_put {A:Set}(f:nat->term symbol A)env n xs o:
 start f n(map(plug env)xs)o=start(fun j=>datum f(nth j env Nil))n xs o.
Proof. destruct n;destruct xs as [|x [|y [|b [|z zs]]]];cbn [map start];rewrite ?put_data;try reflexivity;now rewrite(code_fixed f (fun j=>datum f(nth j env Nil))). Qed.
Lemma start_same {A:Set}(f g:nat->term symbol A)n xs o:(forall x,In x xs->datum f x=datum g x)->start f n xs o=start g n xs o.
Proof. destruct n;destruct xs as [|x [|y [|b [|z zs]]]];cbn [start In];intro H;try reflexivity;
 rewrite ?(H x ltac:(tauto)),?(H y ltac:(tauto)),?(H b ltac:(tauto)),?(code_fixed f g);reflexivity. Qed.
Lemma frame_cat {A:Set}(f:nat->term symbol A)xs ys o:frame_tail f(xs++ys)o=frame_tail f xs(frame_tail f ys o).
Proof. unfold frame_tail;apply fold_right_app. Qed.
Lemma frame_sub {A B:Set}(f:nat->term symbol A)(g:A->term symbol B)xs o:
 sub_term g(frame_tail f xs o)=frame_tail(fun j=>sub_term g(f j))xs(sub_term g o).
Proof. induction xs as [|k ks IH];[reflexivity|];destruct k;unfold frame_tail in *;cbn [ fold_right frame_site spine List.app sub_term map] in IH|-*;rewrite IH,?datum_sub;reflexivity. Qed.
Lemma frame_put {A:Set}(f:nat->term symbol A)env xs o:frame_tail f(map(plug_frame env)xs)o=frame_tail(fun j=>datum f(nth j env Nil))xs o.
Proof. induction xs as [|k ks IH];[reflexivity|];destruct k;unfold frame_tail in *;cbn [ fold_right frame_site spine List.app map plug_frame] in IH|-*;rewrite IH,?put_data;reflexivity. Qed.
Lemma frame_same {A:Set}(f g:nat->term symbol A)xs o:(forall x,In x(fold_right spine [] xs)->datum f x=datum g x)->frame_tail f xs o=frame_tail g xs o.
Proof. induction xs as [|k ks IH];intro H;[reflexivity|];assert(T:forall x,In x(fold_right spine [] ks)->datum f x=datum g x)by(intros x X;apply H;cbn [fold_right];rewrite slot_values;apply in_or_app;auto);specialize(IH T);destruct k;unfold frame_tail in *;
 cbn [ fold_right frame_site spine List.app map In] in H,IH|-*;rewrite IH;repeat match goal with |-context[datum f ?x]=>rewrite(H x ltac:(tauto))end;reflexivity. Qed.
Definition apply_env env(r:instruction):instruction:=let '(n,xs,ks):=r in(n,map(plug env)xs,map(plug_frame env)ks).
Lemma launch_sub {A B:Set}(f:nat->term symbol A)(g:A->term symbol B)r o:sub_graph g(launch f r o)=launch(fun j=>sub_term g(f j))r(sub_term g o).
Proof. destruct r as [[n xs]ks];unfold launch;rewrite start_sub,frame_sub;reflexivity. Qed.
Lemma launch_put {A:Set}(f:nat->term symbol A)env r o:launch f(apply_env env r)o=launch(fun j=>datum f(nth j env Nil))r o.
Proof. destruct r as [[n xs]ks];unfold launch,apply_env;rewrite start_put,frame_put;reflexivity. Qed.
Lemma launch_same {A:Set}(f g:nat->term symbol A)r o:(forall j,In j(flat_map wires(fields r))->f j=g j)->launch f r o=launch g r o.
Proof. destruct r as [[n xs]ks];unfold fields,launch;intro E;assert(G:forall x,In x(xs++fold_right spine [] ks)->datum f x=datum g x)by(intros x I;apply PRAMPortData.agreement;intros j J;apply E,in_flat_map;exists x;auto);
 rewrite(frame_same f g ks o ltac:(intros x I;apply G,in_or_app;auto));apply start_same;intros;apply G,in_or_app;auto. Qed.
Lemma fill_launch {A:Set}(f:nat->term symbol A)base xs r o:Permutation(flat_map wires(fields r))(seq 0(length xs))->
 sub_graph(load base(map(datum f)xs++[o]))(launch var r(var(length xs)))=launch f(apply_env xs r)o.
Proof. intro P;rewrite launch_sub,launch_put;cbn [sub_term];unfold load;
 replace(length xs)with(length(map(datum f)xs))at 1 by(now rewrite length_map);rewrite last_slot;
 apply launch_same;intros j I;apply slot;apply(Permutation_in _ P)in I;apply in_seq in I;lia. Qed.
