(** Open the physical 19 fields and the destination context witness together.
    The input tape remains the same term throughout both eliminations. *)
From Stdlib Require Import List.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFormationGraph Require CutFrames.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition compose G J K f g (m:mv G J f)(v:mv J K g):mv G K(fun i=>g(f i)).
Proof. intros A p;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply v,m,p. Qed.

Definition use G mode e j y seed Z:=forall J f,mv G J f->forall tape w m,
 (forall i,i<19->derives J(Le(w i)(rn f(e 0))))->
 derives J(CutFrames.traces mode(act f e)w tape(rn f seed))->
 derives J(CutFrames.syntax mode(act f e)w(rn f j)(rn f y))->
 derives J(fact(rn f(e 6))(Succ(rn f(e 5)))Natural[w 2;m])->
 derives J(fact(rn f(e 6))(Succ(rn f(e 5)))Context[m;w 3])->
 derives J(rename_formula f Z).

Theorem read G mode e tape j y seed Z
 (open:derives G(RoundLogic.call(Frame.opened mode)[tape;j;y;seed]e))
 (visit:use G mode e j y seed Z):derives G Z.
Proof.
 rewrite Frame.opened_at in open.
 eapply(RoundLogic.eliminate G 19 _ (Frame.template mode)[tape;j;y;seed]e _ open);intros J f m w fit body.
 cbn [map]in body;rewrite Frame.packet in body.
 pose(valid:=and_right _ _ _ body).
 eapply(RoundLogic.eliminate J 1 _ Frame.witness[w 2;w 3](act f e) _ valid);intros K g v t bound data.
 change(derives K(RoundLogic.call Frame.witness[t 0;rn g(w 2);rn g(w 3)](act g(act f e))))in data;rewrite Frame.literal in data.
 pose(key:=RoundLogic.call(Frame.template mode)(front 19 w++[rn f tape;rn f j;rn f y;rn f seed])(act f e)).
 assert(entry:derives J key)by(unfold key;rewrite Frame.packet;exact body).
 pose proof(v _ entry)as whole;unfold key in whole;rewrite RoundLogic.call_ren,map_app in whole;cbn [map]in whole.
 unfold front in whole;rewrite map_map in whole.
 rewrite(RoundLogic.call_ext _ _ _ (act(fun i=>g(f i))e))in whole by(intro;apply ArithmeticEquality.rename_term_comp).
 repeat rewrite ArithmeticEquality.rename_term_comp in whole.
 change(derives K(RoundLogic.call(Frame.template mode)(front 19(act g w)++
   [rn(fun i=>g(f i))tape;rn(fun i=>g(f i))j;rn(fun i=>g(f i))y;rn(fun i=>g(f i))seed])(act(fun i=>g(f i))e)))in whole.
 rewrite Frame.packet in whole;pose(layout:=and_left _ _ _ whole).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(visit K _ (compose _ _ _ _ _ m v)(rn(fun i=>g(f i))tape)(act g w)(t 0)).
 - intros i h;pose proof(v _ (fit i h))as bound0;cbn [rename_formula]in bound0;rewrite ArithmeticEquality.rename_term_comp in bound0;exact bound0.
 - exact(and_left _ _ _ layout).
 - exact(and_right _ _ _ layout).
 - unfold Frame.data,act,mapped in data;cbv beta in data;repeat rewrite ArithmeticEquality.rename_term_comp in data;exact(and_left _ _ _ data).
 - unfold Frame.data,act,mapped in data;cbv beta in data;repeat rewrite ArithmeticEquality.rename_term_comp in data;exact(and_right _ _ _ data).
Qed.
Print Assumptions read.
