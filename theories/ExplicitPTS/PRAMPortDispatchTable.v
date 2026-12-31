From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetNativeRules NetDispatcher NetDispatchCompiled NetDispatchSites PRAMPatternRules
 PRAMDispatchSubstitution PRAMDispatchTemplates PRAMDispatchLocal PRAMCompiledLocal PRAMPortDispatch RAMPortGraph.
Import ListNotations.
Set Universe Polymorphism.
Definition bound:=5+created(pool NetDispatchCompiled.command)+created(pool answer).
Lemma covers k:2+created(pool k)<=bound. Proof. unfold bound;destruct k;lia. Qed.
Lemma member_name k q:installed k q=true->In q(NetDispatchSites.table(pool k)).
Proof. unfold installed;destruct(in_dec _ _ _);intuition congruence. Qed.
Lemma selected_rule q h s:PRAMDispatchTemplates.rule q h=Some s->selected q h=true.
Proof. unfold PRAMDispatchTemplates.rule;destruct(selected q h);cbn [andb];[auto|discriminate]. Qed.
Definition properties (k:NetDispatchCompiled.stage) q h t:=selected q h=true /\PRAMPortDispatch.live t /\Permutation(envelope t)(seq 0(index q h)) /\
 graph_arity aux(frame var t(var(index q h)))=true /\ RAMPortGraph.size(frame var t(var(index q h)))<=bound.
Lemma normal_properties k q h s:
 In q(NetDispatchSites.table(pool k))->PRAMDispatchTemplates.rule q h=Some s->properties k q h(running k s).
Proof. intros I R;destruct(linear_rule _ _ _ _ (member _ _ _ I)R)as [P W];rewrite entry_edges in P;unfold properties;
 split;[apply (selected_rule _ _ _ R)|split;[constructor|split;[exact P|split;[apply draw_arity|]]]].
 eapply Nat.le_trans;[apply charge|eapply Nat.le_trans;[apply Nat.add_le_mono_l,W|apply covers]]. Qed.
Local Opaque pool another created.
Lemma next_properties k q h t:In q(NetDispatchSites.table(pool k))->next k q h=Some t->properties k q h t.
Proof.
 intros I;destruct q as [ps|p ps cs seen n v|ps seen n v| | ].
 1-3:destruct k;cbn [next];destruct(PRAMDispatchTemplates.rule _ h)as [s|]eqn:R;try discriminate;intros E;inversion E;subst;now apply normal_properties.
 all:destruct k,h;cbn [next];try discriminate;intro E;inversion E;subst;unfold properties;repeat split;try reflexivity;
 try apply Permutation_refl;try apply draw_arity;change(2<=bound)||change(1<=bound)||change(3<=bound);unfold bound;lia.
Qed.
Definition sign h:=match h with returned_roots=>Pulse|PRAMDispatchTemplates.positive k=>Data k end.
Lemma input_arity q h:selected q h=true->aux(sign h)+aux(Desk NetDispatchCompiled.command q)=S(index q h).
Proof. destruct h as [|k];destruct q as [ps|p ps [|[|r] cs] seen [|n] v|ps seen n v| | ];cbn [selected pending sign aux slots index inputs];try discriminate;intros;lia. Qed.
Lemma internals A s(f:nat->term symbol A)o:bound_linear(frame f s o).
Proof. destruct s;cbn [frame];try exact I;destruct(pending(site phase)),(roots phase);exact I. Qed.
Lemma output_signature k q h rhs:output k q h=Some rhs->
 Permutation(free_names rhs)(seq 0(aux(sign h)+aux(Desk k q))) /\bound_linear rhs /\graph_arity aux rhs=true /\size rhs<=bound.
Proof. unfold output;destruct(installed k q)eqn:K;[|discriminate];destruct(next k q h)as [t|]eqn:T;[|discriminate];intro E;inversion E;subst;
 destruct(next_properties _ _ _ _ (member_name k q K)T)as [S [L [P [Ar B]]]].
 split;[|split;[apply internals|auto]];rewrite(draw_boundary _ _ L).
 change(aux(Desk k q))with(aux(Desk NetDispatchCompiled.command q));rewrite(input_arity _ _ S);
 rewrite <-Nat.add_1_r at 1;rewrite(seq_app(index q h)1 0);cbn [seq Nat.add];apply Permutation_app_tail,P. Qed.
Theorem signature:rules_well_formed PRAMPortDispatch.positive aux PRAMPortDispatch.table bound.
Proof. intros p n rhs;destruct p as [h| |u z| ],n as [j| |k q| ];cbn [PRAMPortDispatch.table];try solve[intro E;discriminate E].
 - intro R;split;[reflexivity|split;[reflexivity|apply(output_signature k q(PRAMDispatchTemplates.positive h)rhs R)]].
 - intro R;split;[reflexivity|split;[reflexivity|apply(output_signature k q returned_roots rhs R)]].
Qed.
