(** Prepare the two full substitutions and the two selected proof keys
    for the caller's conversion, using one privately allocated equation model. *)
From ManuscriptPricedInputs Require Receive.
From ManuscriptPricedJoin Require Join Key.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitFamilies Require Cuts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptUntaggedEquality Require StageModels StageAllocation.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptSourceSix Require Import SignedRows.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation Q := Double.ceiling.
Local Opaque ArithmeticTermTowerBounds.iterate.

Definition consume G n u B T w b v D Y o t eb eu d Z :=
 forall J f,moves G J f->forall U P X K,
 derives J(raw U P)->derives J(six X K U P)->
 derives J(Cuts.side X K U P(rn f n)(rn f u)(rn f B)(rn f T)(rn f w)(rn f b))->
 derives J(Cuts.side X K U P(rn f n)(rn f v)(rn f D)(rn f Y)(rn f o)(rn f t))->
 derives J(Edge.tree X K(Succ(rn f n))(rn f eb)(rn f b)(rn f t))->
 derives J(Edge.tree X K(rn f n)(unary ESym(rn f eu))(rn f w)(rn f o))->
 le J(unary ESym(rn f eu))(Key.cap 5(rn f d))->derives J(rename_formula f Z).

Theorem construct G W R V H A L S M F N C I n u B T w b v D Y o t eb eu d Z
 (fm:derives G(raw W R))(fs:derives G(six V H W R))
 (am:derives G(raw A L))(asix:derives G(six S M A L))(pm:derives G(raw F N))(cm:derives G(raw C I))
 (cb:derives G(erases V H(Succ n)B b))(cd:derives G(erases V H(Succ n)D t))
 (body:derives G(Edge.tree V H(Succ n)eb b t))
 (co:derives G(erases S M n v o))(cu:derives G(erases S M n u w))(arg:derives G(Edge.tree S M n eu o w))
 (pcut:derives G(Receive.cut F N u B T))(ccut:derives G(Receive.cut C I v D Y))(bill:le G eu(Q d))
 (use:consume G n u B T w b v D Y o t eb eu d Z):derives G Z.
Proof.
 pose(z:=Receive.seed W V A S F C).
 eapply(StageAllocation.open_at G z 0 1(fun _=>256));intros J f m P K group.
 pose(U:=rn f z);pose(X:=Workspace.price U).
 assert(dst:derives J(raw U P))by exact(StageModels.raw_model _ _ _ _ _ _ group).
 assert(recv:derives J(six X(K 0) U P))by exact(snd(StageModels.members _ _ _ _ _ _ group 0 ltac:(lia))).
 pose proof(m _ fm) as fm';pose proof(m _ am)as am';pose proof(m _ pm)as pm';pose proof(m _ cm)as cm'.
 rewrite model_rename in fm',am',pm',cm'.
 pose proof(m _ fs)as fs';pose proof(m _ asix)as asix';rewrite model_ren in fs',asix'.
 pose proof(m _ cb)as cb';pose proof(m _ cd)as cd';pose proof(m _ co)as co';pose proof(m _ cu)as cu'.
 rewrite erases_ren in cb',cd',co',cu'.
 pose proof(m _ body)as body';pose proof(m _ arg)as arg';unfold Edge.tree in body',arg';rewrite fact_rename in body',arg'.
 pose proof(m _ pcut)as pc;pose proof(m _ ccut)as cc;unfold Receive.cut in pc,cc;rewrite fact_rename in pc,cc.
 pose(packet:=Receive.at_receiver J(rn f W)(rn f R)(rn f V)(rn f H)(rn f A)(rn f L)(rn f S)(rn f M)
  (rn f F)(rn f N)(rn f C)(rn f I) U P X(K 0)(rn f n)(rn f u)(rn f B)(rn f T)(rn f w)(rn f b)
  (rn f v)(rn f D)(rn f Y)(rn f o)(rn f t)(rn f eb)(rn f eu)
  fm' fs' am' asix' pm' cm' dst recv(reflexive _ _)(reflexive _ _)cb' cd' body' co' cu' arg' pc cc).
 exact(use J f m U P X(K 0)dst recv(Receive.principal packet)(Receive.caller packet)
  (Receive.family packet)(Receive.operand packet)(Join.sym_key J(rn f d)(rn f eu)(m _ bill))).
Qed.
Print Assumptions construct.
