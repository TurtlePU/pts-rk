From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.
From ManuscriptFormationDepth Require SymbolicRules.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk CostProgram.
From ManuscriptStandaloneWeak Require Site Prepare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Record source G W R V H (a:env):Type:=Source {
 guards:CostProgram.facts G W R(SymbolicRules.guards SymbolicRules.extend a);
 declaration:derives G(row W R Tree[a 7;Site.decl a]);charged:derives G(Depth.tree V H(a 7)(a 8));
 chosen:derives G(row W R Tree[a 11;Site.orig a]);measured:derives G(Depth.tree V H(a 11)(a 12))
}.
Arguments guards {_ _ _ _ _ _} _.
Arguments declaration {_ _ _ _ _ _} _.
Arguments charged {_ _ _ _ _ _} _.
Arguments chosen {_ _ _ _ _ _} _.
Arguments measured {_ _ _ _ _ _} _.
Definition number {G W R V H a}(D:source G W R V H a):=fst(guards D).
Definition context {G W R V H a}(D:source G W R V H a):=fst(snd(guards D)).
Definition annotation {G W R V H a}(D:source G W R V H a):=fst(snd(snd(guards D))).
Definition rank {G W R V H a}(D:source G W R V H a):=fst(snd(snd(snd(guards D)))).
Definition successor {G W R V H a}(D:source G W R V H a):=fst(snd(snd(snd(snd(guards D))))).
Lemma move G J f W R V H a(m:mv G J f)(D:source G W R V H a):
 source J(rename_term f W)(rename_term f R)(rename_term f V)(rename_term f H)(act f a).
Proof.
 assert(step:forall op xs (d:derives G(row W R op xs)),
   derives J(row(rename_term f W)(rename_term f R)op(map(rename_term f)xs))).
 { intros op xs d;pose proof(m _ d)as h;rewrite fact_rename in h;exact h. }
 assert(height:forall c h (d:derives G(Depth.tree V H c h)),derives J(Depth.tree(rename_term f V)(rename_term f H)(rename_term f c)(rename_term f h))).
 { intros c h d;pose proof(m _ d)as r;unfold Depth.tree,Depth.row in r|-*;rewrite fact_rename in r;exact r. }
 constructor.
 - exact(step _ _ (number D),(step _ _ (context D),(step _ _ (annotation D),(step _ _ (rank D),(step _ _ (successor D),tt))))).
 - exact(step _ _ (declaration D)).
 - exact(height _ _ (charged D)).
 - exact(step _ _ (chosen D)).
 - exact(height _ _ (measured D)).
Qed.
Definition outputs (a:env)s T i:=match i with 13=>s|14=>T|_=>a i end.
Theorem with_rows G W R V H U P a s T (D:source G W R V H a)
 (old:derives G(model W R(Succ W)))(raw:derives G(model U P(Succ U)))(le:derives G(Le W U))
 (sc:derives G(row U P Scope[a 2;a 9]))(ty:derives G(row U P Scope[a 2;a 10]))
 (fs:derives G(row U P Shift[Zero;a 9;s]))(ft:derives G(row U P Shift[Zero;a 10;T])):
 Prepare.proof G U P V H(outputs a s T).
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G W U R P op xs le old raw).
 exact(Prepare.ProofData G U P V H (outputs a s T) (copy _ _ (number D))(copy _ _ (context D))(copy _ _ (annotation D))
  (copy _ _ (rank D))(copy _ _ (successor D))(copy _ _ (declaration D))(charged D)(copy _ _ (chosen D))(measured D)sc ty fs ft).
Qed.
