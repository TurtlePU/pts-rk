(** Given a successful source read, any independently obtained counted
    Standard reduct at the same context reads to that same value. The
    cutoff, datatype clocks and the checker for the target scope are independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticTypedModelSyntax ArithmeticFusedZeroSelection ArithmeticStandardChainSyntax ArithmeticStandardChainTransport ArithmeticStandardProgram
 ArithmeticReadbackCommonChain ArithmeticUniformSubstitutionReadback ArithmeticFusedSymbolicReadSubstitution ArithmeticProjectedRawInput ArithmeticModelCarrier
 ArithmeticElementaryReadbackForwardSyntax ArithmeticElementaryReadbackForward ArithmeticElementaryForwardCapacity ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticDevelopedStandardForward.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation cm:=ArithmeticStandardChainSyntax.common. Local Abbreviation path:=ArithmeticStandardProgram.fact.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation price W d:=(ArithmeticElementaryForwardCapacity.limit(Add W d)). Local Abbreviation co:=ArithmeticReadbackCommonChain.result.
Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Definition result G n u z X:=forall J f K e,mv G J f->derives J(conditions K)->derives J(read K(rn f n)(rn f u)e(rn f z))->derives J(rename_formula f X).
Definition fixed G K W R N H S n t d z i u X (mk:derives G(conditions K))(m:derives G(cm W R N H S))
 (start:derives G(co W R N S n t d z))(su:derives G(fact R(Succ W)Scope[n;u]))(reach:derives G(path W S n t i u))
 (sy:derives G(Le(price W d)(syntax_bound K)))(aux:derives G(Le(price W d)(normal_bound K)))
 (go:forall J f e,mv G J f->derives J(read(rename_parameters f K)(rn f n)(rn f u)e(rn f z))->derives J(rename_formula f X)):derives G X.
Proof.
 pose(v:=fun j:nat=>nth j[W;R;N;H;S;n;t;d;z;i;u;syntax_bound K;syntax_table K;normal_bound K;normal_table K]Zero).
 assert(input:derives G(ArithmeticElementaryReadbackForwardSyntax.inputs v)) by (apply and_intro;[exact m|apply and_intro;[exact start|apply and_intro;assumption]]).
 assert(dest:derives G(ArithmeticElementaryReadbackForwardSyntax.destination v)) by
 (apply and_intro;[exact(original_model _ _ mk)|apply and_intro;[exact(normal_model _ _ mk)|apply and_intro;assumption]]).
 pose(c:=ArithmeticElementaryReadbackForward.construct G v input dest).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact c];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(move:=ArithmeticSourceModelWitnesses.under_block 1 G(price W d)F);eapply(go _ (fun j=>1+j)(Var 0)move);exact(here C F) end.
Qed.
Definition supplied G W R N H S n t d z i u X (m:derives G(cm W R N H S))
 (start:derives G(co W R N S n t d z))(su:derives G(fact R(Succ W)Scope[n;u]))(reach:derives G(path W S n t i u))(go:result G n u z X):derives G X.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(price W d));intros J f A E H0 Y move _ _ _ _ mk.
 pose(K:=ArithmeticTypedModelSyntax.instance(rn f(price W d))A E H0 Y).
 assert(pay:rn f(price W d)=price (rn f W)(rn f d)) by (rewrite ArithmeticElementaryForwardCapacity.limit_rename;reflexivity).
 eapply(fixed J K(rn f W)(rn f R)(rn f N)(rn f H)(rn f S)(rn f n)(rn f t)(rn f d)(rn f z)(rn f i)(rn f u)_ mk
 ltac:(lift move m ArithmeticStandardChainSyntax.common_rename)ltac:(lift move start ArithmeticReadbackCommonChain.result_rename)
 ltac:(lift move su fact_rename)ltac:(lift move reach ArithmeticStandardProgram.fact_rename));
 [rewrite <-pay;apply ArithmeticTypedModelSyntax.syntax_cover|rewrite <-pay;apply ArithmeticTypedModelSyntax.normal_cover|].
 intros L g e more rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 exact(go L _ (rename_parameters g K)e(join _ _ _ _ _ move more)ltac:(lift more mk conditions_rename)rd).
Qed.
Theorem along G P A B C D R N H S n t d z i u X (mp:derives G(conditions P))(start:derives G(read P n t d z))
 (m:derives G(chain A B C D R N H S))(reach:derives G(path D S n t i u))(su:sc G n u)(go:result G n u z X):derives G X.
Proof.
 destruct su as [L [Y [my sy]]]. pose(W:=sum[A;B;C;D;L;ArithmeticReadbackCommonChain.limit (syntax_bound P)(normal_bound P)]).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G W X);intros J f U F V T move common.
 pose(P0:=rename_parameters f P).
 assert(incl:derives J(ArithmeticStandardChainSyntax.covers(rn f W)(rn f A)(rn f B)(rn f C)(rn f D))).
 {unfold ArithmeticStandardChainSyntax.covers;repeat first[apply and_intro|apply(move(Le A W));unfold W;ArithmeticFusedZeroSelection.pick|
 apply(move(Le B W));unfold W;ArithmeticFusedZeroSelection.pick|apply(move(Le C W));unfold W;ArithmeticFusedZeroSelection.pick|apply(move(Le D W));unfold W;ArithmeticFusedZeroSelection.pick]. }
 pose(walk:=ArithmeticStandardChainTransport.standard_fact J(rn f A)(rn f B)(rn f C)(rn f D)(rn f R)(rn f N)(rn f H)(rn f S)(rn f W)U F V T(rn f n)(rn f t)(rn f i)(rn f u)
 ltac:(lift move m ArithmeticStandardChainSyntax.chain_rename)common incl ltac:(lift move reach ArithmeticStandardProgram.fact_rename)).
 pose(scope:=ArithmeticModelCarrier.original_fact J(rn f L)(rn f W)(rn f Y)U Scope[rn f n;rn f u]ltac:(apply(move(Le L W));unfold W;ArithmeticFusedZeroSelection.pick)
 ltac:(lift move my model_rename)(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ common) ltac:(lift move sy fact_rename)).
 pose proof(move _ mp)as m0;rewrite conditions_rename in m0.
 assert(input:derives J(ArithmeticReadbackCommonChain.input (syntax_bound P0)(normal_bound P0)(syntax_table P0)(normal_table P0)(rn f n)(rn f t)(rn f d)(rn f z))) by
 (apply and_intro;[exact(original_model _ _ m0)|apply and_intro;[exact(normal_model _ _ m0)|lift move start ArithmeticTypedSourcePackets.read_rename]]).
 assert(paid:derives J(Le(ArithmeticReadbackCommonChain.limit(syntax_bound P0)(normal_bound P0))(rn f W))).
 {change (derives J(Le(ArithmeticReadbackCommonChain.limit(rn f(syntax_bound P))(rn f(normal_bound P)))(rn f W)));
 rewrite <-ArithmeticUniformSubstitutionReadback.readback_limit_rename;apply(move(Le _ W));unfold W;ArithmeticFusedZeroSelection.pick. }
 pose(copied:=ArithmeticReadbackCommonChain.export _ _ _ _ _ _ _ _ _ _ _ _ _ _ input common (ArithmeticUniformSubstitutionReadback.readback_capacity _ _ _ _ paid)).
 eapply(supplied _ _ _ _ _ _ _ _ _ _ _ _ _ common copied scope walk);intros K g Z0 e more ok rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 exact(go K _ Z0 e(join _ _ _ _ _ move more)ok rd).
Qed.
End ArithmeticDevelopedStandardForward.
Print Assumptions ArithmeticDevelopedStandardForward.along.
