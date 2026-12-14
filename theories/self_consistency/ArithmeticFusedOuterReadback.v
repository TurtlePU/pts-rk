(** Identify a physical singleton replacement with the output named by the
    original substitution/readback row. The comparison table can be chosen
    independently of the table that proves the endpoint typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryProgram
 ArithmeticTypedSourceSingletonReadback ArithmeticTypedSourceApplicationReadback ArithmeticTypedSourceTransfer
 ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticReadbackFunctionality
 ArithmeticNeutralClassifierReadback ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticSourceTypedEndpoint.
Module ArithmeticFusedOuterReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation readable:=ArithmeticTypedSourceApplicationReadback.readable.
Local Abbreviation raw:=ArithmeticTypedSourceSingletonReadback.raw.
Local Abbreviation worker:=ArithmeticTypedSourceSingletonReadback.worker.
Local Abbreviation read0:=ArithmeticTypedSourcePackets.read.
Local Abbreviation includes:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P) (syntax_table P)
 (normal_bound P) (normal_table P) n U t u x h).
Definition unique G Q n x h u v (mq:derives G (models Q))
 (given:derives G (read0 Q n x h u)) (computed:derives G (readable Q n x v)):derives G (Eq u v).
Proof.
 pose proof (renaming _ _ S mq) as m;rewrite ArithmeticTypedSourceTransfer.models_rename in m.
 pose proof (renaming _ _ S given) as r;rewrite ArithmeticTypedSourcePackets.read_rename in r.
 eapply ex_elim;[exact computed|].
 eapply (ArithmeticReadbackFunctionality.readback_unique _ true);[apply under;exact (and_left _ _ _ m)|
  apply under;exact (and_right _ _ _ m)|apply under;exact r|eapply and_right;apply here].
Defined.
Definition identify G P K Q n I U t u x h v d c
 (mk:derives G (conditions K)) (pk:derives G (includes P K)) (pq:derives G (includes P Q))
 (cover:derives G (ArithmeticTypedSourceSingletonReadback.covers K Q))
 (scope:derives G (raw K Scope [Succ n;t])) (arg:derives G (raw K Scope [n;U]))
 (identity:derives G (worker K ArithmeticHereditaryProgram.Identity [n;I]))
 (env:derives G (worker K ArithmeticHereditaryProgram.EnvScope [n;n;I]))
 (fit:derives G (ArithmeticTypedSourceLeafPackets.fits (worker_bound K) (ArithmeticTypedSourceSingletonReadback.heads n I U U)))
 (quote_arg:derives G (read0 K n U d U)) (quote_body:derives G (read0 K (Succ n) t c t))
 (op:derives G (ArithmeticTypedEnvironmentSyntax.replaced K (Succ Zero) n (ext I U) t v))
 (row:derives G (rhs P n U t u x h)):derives G (Eq u v).
Proof.
 eapply (unique G Q n x h u v);[exact (and_left _ _ _ (and_right _ _ _ pq))| |].
 - exact (ArithmeticTypedSourceTransfer.auxiliary G P Q ArithmeticNormalizedProgram.ReadN [n;x;h;u] pq (and_right _ _ _ row)).
 - eapply (ArithmeticTypedSourceSingletonReadback.classifier G K Q (Succ Zero) n I U t x U d c t v);
   first [eassumption|exact (ArithmeticTypedSourceTransfer.numeric G P K Substitute [Zero;U;t;x] pk (and_left _ _ _ row))].
Defined.
Definition typed G H N n D u v z V c (include:derives G (includes H N)) (eu:derives G (Eq u v)) (ez:derives G (Eq z V))
 (out:derives G (ArithmeticSourceTypedEndpoint.typed H n D v V c)):derives G (ArithmeticSourceTypedEndpoint.typed N n D u z c).
Proof.
 pose (a:=symmetry _ _ _ eu). pose (b:=symmetry _ _ _ ez).
 unfold ArithmeticSourceTypedEndpoint.typed in *.
 pose (tu:=ArithmeticTypedSourceTransfer.auxiliary G H N ArithmeticNormalizedProgram.Typing [n;D;v;V] include (and_left _ _ _ out)).
 pose (nu:=ArithmeticTypedSourceTransfer.auxiliary G H N ArithmeticNormalizedProgram.Normal [n;v] include (and_left _ _ _ (and_right _ _ _ out))).
 pose (tc:=ArithmeticTypedSourceTransfer.auxiliary G H N ArithmeticNormalizedProgram.Typing [n;D;V;unary TSort c] include (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ out)))).
 pose (nc:=ArithmeticTypedSourceTransfer.auxiliary G H N ArithmeticNormalizedProgram.Normal [n;V] include (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ out)))).
 apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticFactTransport.transport;[|exact tu| |exact nu| |exact tc| |exact nc];
 repeat first [split|apply eq_reflexivity|exact a|exact b|exact tt].
Defined.
End ArithmeticFusedOuterReadback.
Print Assumptions ArithmeticFusedOuterReadback.identify.
Print Assumptions ArithmeticFusedOuterReadback.typed.
