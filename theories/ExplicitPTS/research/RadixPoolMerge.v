From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** Disjoint controllers share exactly the data agents and rules of [Common]. *)
Section Union.
 Variables (Left Right Common:Set)(lc:Common->Left)(rc:Common->Right)(lp:Left->option Common)(rp:Right->option Common).
 Inductive label:Set:=L(l:Left)|R(r:Right).
 Definition joinr r:label:=match rp r with Some c=>L(lc c)|None=>R r end.
 Definition view s:=match s with L l=>option_map rc(lp l)|R r=>match rp r with None=>Some r|Some _=>None end end.
 Hypotheses(lref:forall c,lp(lc c)=Some c)(linv:forall l c,lp l=Some c->lc c=l)
   (rref:forall c,rp(rc c)=Some c)(rinv:forall r c,rp r=Some c->rc c=r).
 Lemma seen r:view(joinr r)=Some r.
 Proof. unfold joinr,view;destruct(rp r)as[c|]eqn:E;[rewrite lref;cbn [option_map];now rewrite(rinv E)|now rewrite E]. Qed.
 Lemma own s r:view s=Some r->joinr r=s.
 Proof. destruct s as[l|u];unfold view,joinr.
 - destruct(lp l)as[c|]eqn:E;try discriminate;intros H;injection H as <-;rewrite rref,(linv E);reflexivity.
 - destruct(rp u)eqn:E;try discriminate;intro H;injection H as <-;now rewrite E. Qed.
 Variables(pL:Left->bool)(pR:Right->bool)(aL:Left->nat)(aR:Right->nat).
 Definition pos s:=match s with L l=>pL l|R r=>pR r end.
 Definition aux s:=match s with L l=>aL l|R r=>aR r end.
 Hypotheses(cpol:forall c,pL(lc c)=pR(rc c))(caux:forall c,aL(lc c)=aR(rc c)).
 Lemma pol_r s:pos(joinr s)=pR s. Proof. unfold joinr;destruct(rp s)as[c|]eqn:E;[cbn[pos];rewrite cpol,(rinv E)|];reflexivity. Qed.
 Lemma aux_r s:aux(joinr s)=aR s. Proof. unfold joinr;destruct(rp s)as[c|]eqn:E;[cbn[aux];rewrite caux,(rinv E)|];reflexivity. Qed.
 Variables(ltab:Left->Left->option(graph@{Set Set Set Set} Left nat))(rtab:Right->Right->option(graph@{Set Set Set Set} Right nat))(ctab:Common->Common->option(graph@{Set Set Set Set} Common nat)).
 Definition lifted p n:=match view p,view n with Some x,Some y=>option_map(place joinr)(rtab x y)|_,_=>None end.
 Definition table p n:=match p,n with L x,L y=>option_map(place L)(ltab x y)|_,_=>lifted p n end.
 Lemma left_table x y:table(L x)(L y)=option_map(place L)(ltab x y). Proof. reflexivity. Qed.
 Hypotheses(lrule:forall x y,ltab(lc x)(lc y)=option_map(place lc)(ctab x y))(rrule:forall x y,rtab(rc x)(rc y)=option_map(place rc)(ctab x y)).
 Lemma same c:joinr(rc c)=L(lc c). Proof. unfold joinr;now rewrite rref. Qed.
 Lemma word_ext {U:Set}(i j:Common->label)(Eq:forall a,i a=j a)(t:term Common U):rename i t=rename j t.
 Proof. induction t using terms;cbn;[reflexivity|rewrite Eq;f_equal;induction H;cbn;congruence]. Qed.
 Lemma place_ext {U:Set}(i j:Common->label)(Eq:forall a,i a=j a)(g:graph Common U):place i g=place j g.
 Proof. induction g;cbn;rewrite ?IHg,?IHg1,?IHg2;try reflexivity;now rewrite !(word_ext i j Eq). Qed.
 Lemma right_table x y:table(joinr x)(joinr y)=option_map(place joinr)(rtab x y).
 Proof. unfold joinr at 1 2;destruct(rp x)as[c|]eqn:A,(rp y)as[d|]eqn:B.
 - rewrite <-(rinv A),<-(rinv B),left_table,lrule,rrule;destruct(ctab c d)as[g|];[cbn[option_map];rewrite !place_twice;f_equal;apply place_ext;symmetry;apply same|reflexivity].
 - cbn [table];unfold lifted;cbn [view];rewrite lref,B;cbn [option_map];now rewrite(rinv A).
 - cbn [table];unfold lifted;cbn [view];rewrite lref,A;cbn [option_map];now rewrite(rinv B).
 - cbn [table];unfold lifted;cbn [view];now rewrite A,B. Qed.
 Lemma bounded k l:rules_well_formed pL aL ltab k->rules_well_formed pR aR rtab l->rules_well_formed pos aux table(Nat.max k l).
 Proof. intros HL HR p n g G;destruct p as[x|x],n as[y|y].
 1:{rewrite left_table in G;destruct(ltab x y)as[z|]eqn:Z;try discriminate;injection G as <-;destruct(@embedded _ _ L pL pos aL aux ltab k x y z(fun _=>eq_refl)(fun _=>eq_refl)HL Z)as[P[N[F[B[A C]]]]];repeat split;try assumption;lia. }
 all:match type of G with table ?p ?n=Some _=>change(lifted p n=Some g)in G end;unfold lifted in G;
 repeat match type of G with context[view ?x]=>let X:=fresh in destruct(view x)as[X|]eqn:?;try discriminate end;
 match type of G with option_map _ (rtab ?x ?y)=Some _=>destruct(rtab x y)as[z|]eqn:Z;try discriminate;injection G as <-;
 match goal with K:view _ =Some x,J:view _=Some y|-_=>rewrite <-(own _ K),<-(own _ J)end;
 destruct(@embedded _ _ joinr pR pos aR aux rtab l x y z pol_r aux_r HR Z)as[P[N[F[B[A C]]]]];repeat split;try assumption;lia end. Qed.
End Union.
