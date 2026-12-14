(** Insert the literal constructor surrounding recursive calls. All internal
    cells share the incoming operand. A saved child may have performed a
    binder lift, witnessed at the edge adjacent to the saved row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticTermTowerBounds ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions.
From ManuscriptPassCertificateCost Require Rewrite TraceBuild Double.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation Q:=Double.ceiling. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Inductive shape:=copy(x:term)|raw(x y:term)|select(x:term)|saved(u x y:term)|cell(left right:shape).
Fixpoint source s:=match s with copy x|raw x _|select x|saved _ x _=>x|cell l r=>pair_term(source l)(source r)end.
Fixpoint result z s:=match s with copy x=>x|raw _ y|saved _ _ y=>y|select _=>z|cell l r=>pair_term(result z l)(result z r)end.
Definition operand z s:=match s with saved u _ _=>u|_=>z end.
Fixpoint ready G V H B z s:Type:=match s with
 |copy _|select _=>unit
 |raw _ y=>derives G(Le y B)
 |saved u x y=>(derives G(Le u(sq z))*derives G(Rewrite.row V H B u x y))%type
 |cell l r=>(ready G V H B z l*ready G V H B z r)%type end.
Lemma edge G V H B z s(A:ready G V H B z s):derives G(Le(operand z s)(sq z)).
Proof. destruct s;try apply ArithmeticPairSquaring.lower;exact(fst A). Qed.
Theorem build G W V H B z d h s(M:derives G(Rewrite.table V H))(fund:derives G(Le(it 256 W)V))
 (limit:derives G(Le(Q(Double.score d h))(it 32 W)))(base:derives G(Le B(Q d)))(op:derives G(Le z(Q d)))
 (src:derives G(Le(source s)(Q h)))(rows:ready G V H B z s):
 derives G(Rewrite.row V H B(operand z s)(source s)(result z s)).
Proof.
 revert src rows;induction s as [x|x y|x|u x y|l ihl r ihr];intros src rows.
 - pose(a:=fun i=>nth i[B;z;x]Zero).
   exact(and_left _ _ _ (TraceBuild.write G W V H Rewrite.unchanged a d h M fund limit
    ltac:(intros i xs e;destruct i;discriminate)(eq_reflexivity _ _)base op src)).
 - pose(a:=fun i=>nth i[B;z;x;y]Zero).
   exact(and_left _ _ _ (TraceBuild.write G W V H Rewrite.payload a d h M fund limit
    ltac:(intros i xs e;destruct i;discriminate)rows base op src)).
 - pose(a:=fun i=>nth i[B;z;x]Zero).
   exact(and_left _ _ _ (TraceBuild.write G W V H Rewrite.selected a d h M fund limit
    ltac:(intros i xs e;destruct i;discriminate)(eq_reflexivity _ _)base op src)).
 - exact(snd rows).
 - pose(L:=ihl (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.left_bound G(source l)(source r)))src)(fst rows)).
   pose(R:=ihr (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(source l)(source r)))src)(snd rows)).
   pose(a:=fun i=>nth i[B;z;source l;source r;result z l;result z r;operand z l;operand z r]Zero).
   assert(children:TraceBuild.children G V H Rewrite.fork a).
   { intros [|[|i]] xs e;cbn [Rewrite.kids nth_error]in e;try(destruct i;discriminate);injection e as <-; [exact L|exact R]. }
   exact(and_left _ _ _ (TraceBuild.write G W V H Rewrite.fork a d h M fund limit children
     (and_intro _ _ _(edge _ _ _ _ _ l(fst rows))(edge _ _ _ _ _ r(snd rows)))base op src)).
Qed.
Print Assumptions build.
