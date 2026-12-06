(** The six concrete observers run on the chosen original formation. *)
From ManuscriptShiftHandler Require Handler.
From ManuscriptShiftAllocator Require Source.
From ManuscriptStandaloneWeak Require Site.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Theorem from_rows G B R V H a Z (W:=Workspace.price B)
 (rows:Site.rows G W R V H a)(src:derives G(model W R(Succ W)))(dim:derives G(Depth.model V H))
 (old:derives G(Le V W))(fits:forall i,i<17->derives G(Le(a i)B))
 (use:Source.consume G B R a Z):derives G Z.
Proof. exact(Source.from_rows G B R V H a Z Handler.all rows src dim old fits use). Qed.
Print Assumptions from_rows.
