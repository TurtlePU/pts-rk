(** Both directions of a written contextual beta step in the actual
    terminal service. The two root grafts discharge the sole callback. *)
From ObserverContextWalk Require Root Endpoint.
From ObserverContextWalk Require Import Survey Driver.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
From ObserverExpansionRoots Require Roots.
From ManuscriptCostedContext Require TerminalAction.

Theorem roots dir:Root.action dir.
Proof.
 intros G W R V H U K X O Y J z N a E A b u y q d p k;
 exact (Roots.both G W R V H U K X O Y J z N dir a E A b u y q d p k).
Qed.

Theorem transform G e tag dir d n c x y a E q p k (models:derives G(premises e))
 (written:derives G(step e n c x y)) (old:derives G(input e tag a E(incoming dir x y)q d p k))
 (limit:derives G(Le k(e 13))):
 derives G(result e tag a E(incoming dir y x)q p k).
Proof. exact(Driver.run G e tag dir (roots dir) d n c x y a E q p k models written old limit). Qed.

Theorem contextual_action:TerminalAction.contextual_action.
Proof. exact (Endpoint.terminal roots). Qed.
Print Assumptions roots.
Print Assumptions transform.
Print Assumptions contextual_action.
