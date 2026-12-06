(** The original Tree and depth are built on the identical literal node.
    A single elementary receiver admits the entire height interval. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require GraftBudget RawGraft.
From ManuscriptFormationHeight Require Depth DepthView Construct.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticExponentLaws ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation budget:=GraftBudget.budget.
Definition digit:=GraftBudget.node.
Fixpoint written G Q R ps js :Type:=match ps,js with
 |[],[]=>unit|p::ps,j::js=>(derives G(rr Q R Tree[p;j])*written G Q R ps js)%type
 |_,_=>False end.
Lemma forest G B Q R h ps js
 (target:derives G(model Q R(Succ Q)))(room:derives G(GraftBudget.room B Q h))
 (arity:length ps<=4)(labels:derives G(Le(codes js)B))
 (cost:field_envelopes G(budget B h)ps)(valid:written G Q R ps js):
 derives G(rr Q R Children[codes ps;codes js]).
Proof.
 revert js labels valid;induction ps as [|p ps ih];intros [|j js] labels valid;try contradiction.
 - apply RawGraft.nil_row;[exact target|]. eapply GraftBudget.head_room;
   [exact room|apply GraftBudget.nil_fits|apply GraftBudget.nil_fits].
 - pose(tail:=ih ltac:(cbn in arity;lia)(snd cost)js (Construct.right_bound _ _ _ _ labels)(snd valid)).
   apply(RawGraft.cons_row _ _ _ _ _ _ _ target (fst valid)tail).
   eapply GraftBudget.head_room;[exact room| |exact(GraftBudget.raw _ _ _ _ labels)].
   eapply(GraftBudget.paid _ _ _ (length(p::ps)));[lia|].
   exact(GraftBudget.list_fits _ _ _ (GraftBudget.nil_fits G B h) cost).
Qed.
Definition result Q R V H B h j r ps:=And(envelope(budget B h)(digit j r ps))
 (And(rr Q R Tree[digit j r ps;j])(Depth.tree V H(digit j r ps)h)).
Theorem node G B Q R V H h j r ps js
 (target:derives G(model Q R(Succ Q)))(depth:derives G(Depth.model V H))
 (room:derives G(GraftBudget.room B Q h))(height_room:derives G(Le(Workspace.price Q)V))
 (height_fits:derives G(Le(Succ h)Q))(arity:length ps<=4)
 (jbound:derives G(Le j B))(rbound:derives G(Le r B))(labels:derives G(Le(codes js)B))
 (rule:derives G(rr Q R Rule[r;j;codes js]))
 (cost:field_envelopes G(budget B h)ps)(valid:written G Q R ps js)
 (measured:forall i p,nth_error ps i=Some p->derives G(DepthView.below V H p(Succ h))):
 derives G(result Q R V H B(Succ h)j r ps).
Proof.
 pose(pc:=GraftBudget.rebuilt G B h j r ps arity (GraftBudget.raw _ _ _ _ jbound)(GraftBudget.raw _ _ _ _ rbound)cost).
 pose(ch:=forest _ _ _ _ _ _ _ target room arity labels cost valid).
 pose(tr:=RawGraft.node_row _ _ _ _ _ _ _ target rule ch
   (GraftBudget.head_room G B Q h Tree (digit j r ps)j room pc (GraftBudget.raw G B(Succ h)j jbound))).
 apply and_intro;[exact pc|apply and_intro;[exact tr|]].
 exact(Construct.node _ _ _ _ _ _ _ _ depth height_room height_fits (Workspace.field _ _ _ _ _ 0 tr)measured).
Qed.
(** Both size guards follow from the bound on the labels and the largest
    allowed height. All calls can use this same raw receiver. *)
Lemma fixed G B Q cap h (cap_fit:derives G(Le cap Q))(less:derives G(Le(Succ h)cap))
 (funded:derives G(Le(GraftBudget.limit B cap)Q)):
 (derives G(GraftBudget.room B Q h)*derives G(Le(Succ h)Q))%type.
Proof.
 split;[unfold GraftBudget.room,GraftBudget.limit in *;eapply transitive;[|exact funded];
 apply ArithmeticExponentLaws.monotone,level_monotone,GraftBudget.mono,less|exact(transitive _ _ _ _ less cap_fit)].
Qed.
Print Assumptions node.
Print Assumptions fixed.
