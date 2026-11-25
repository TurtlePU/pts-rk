(** Synchronize two actual operand sweeps through two original single
    substitutions. The resulting parallel development uses one common
    finite graph, chosen after all four independent observers are known. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticSuccessorDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticModelCarrier ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionSquare ArithmeticSuperdevelopmentSquareAt
 ArithmeticSuperdevelopmentSubstitutionSupply ArithmeticSuperdevelopmentComparisonTables ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram
 ArithmeticParallelPassObservation ArithmeticSuperdevelopmentBinder ArithmeticSuperdevelopmentPass ArithmeticFusedZeroSelection ArithmeticFusedOuterComparison ArithmeticProjectedRawInput
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticGuardedSweepAbsorption ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGuardedSubstitutionSweep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation rf:=rename_formula. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation super:=ArithmeticSuperdevelopment.model. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation lim:=ArithmeticSuperdevelopmentSubstitutionSupply.limit. Local Abbreviation law:=ArithmeticSuperdevelopmentSquareAt.law.
Local Abbreviation fields:=ArithmeticSuperdevelopmentSubstitutionSquare.fields.
Definition raw W R b x u:=fact R (Succ W) Substitute [Zero;x;b;u].
Lemma raw_ren W R b x u f:rf f (raw W R b x u)=raw (rn f W)(rn f R)(rn f b)(rn f x)(rn f u).
Proof. apply fact_rename. Qed.
Definition promote G p W R H n t u (mp:derives G (frame p))(mr:derives G (model W R (Succ W)))(mh:derives G (super W R (Succ W) H))
 (outer:derives G (Le (p 0) W))(inner:derives G (Le (p 2) W))(edge:derives G (actual p n t u)):derives G (pass W H n t u).
Proof. eapply ArithmeticSuperdevelopmentPass.from_pass;[exact outer|apply ArithmeticSuccessorDeductions.successor_monotone;exact inner|eapply ArithmeticModelCarrier.original_included;[exact inner|eapply and_left;exact mp|exact mr]|eapply and_right;eapply and_right;exact mp|exact mh|exact edge]. Defined.
Local Abbreviation opt:=ArithmeticSuperdevelopmentBinder.observed.
Definition promote_body G p W R H n t u (mp:derives G (frame p))(mr:derives G (model W R (Succ W)))(mh:derives G (super W R (Succ W) H))
 (outer:derives G (Le (p 0) W))(inner:derives G (Le (p 2) W))(edge:derives G (obs p n t u)):derives G (opt W H n t u).
Proof.
 eapply or_elim;[exact edge|apply or_left;eapply and_right;apply here|apply or_right].
 eapply (promote _ p);[apply under;exact mp|apply under;exact mr|apply under;exact mh|apply under;exact outer|apply under;exact inner|apply here].
Defined.
Definition square_at G W R H F L n b c x y u v (sq:derives G (law W H R (Succ W) F (Succ W) L))
 (size:fields G L [v;u;y;x;c;b;n])(sb:derives G (fact F (Succ W) Scope [Succ n;b]))(sx:derives G (fact F (Succ W) Scope [n;x]))
 (ob:derives G (opt W H (Succ n)b c))(ox:derives G (pass W H n x y))(r0:derives G (raw W R b x u))(r1:derives G (raw W R c y v)):derives G (pass W H n u v).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 7 G L _ (fun i=>nth i [v;u;y;x;c;b;n] Zero) size sq) as a.
 rewrite ArithmeticSuperdevelopmentSquareAt.guarded_subst,!ArithmeticLocalAssignments.assign_up in a.
 pose (d:=imp_elim _ _ _ a (and_intro _ _ _ sb sx)).
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ d ob) ox) r0) r1).
Defined.
Local Ltac member xs:=unfold xs;repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
Definition optional p n b c:=Or (Eq b c)(obs p n b c).
Lemma optional_ren p n b c f:rf f (optional p n b c)=optional (ren f p)(rn f n)(rn f b)(rn f c).
Proof. unfold optional;cbn [rename_formula];rewrite obs_rename;reflexivity. Qed.
Definition supply_optional G p q W0 R0 W1 R1 n b c x y u v Z (mp:derives G (frame p))(mq:derives G (frame q))
 (m0:derives G (model W0 R0 (Succ W0)))(m1:derives G (model W1 R1 (Succ W1)))
 (eb:derives G (optional p (Succ n)b c))(ex:derives G (actual q n x y))(s0:derives G (raw W0 R0 b x u))(s1:derives G (raw W1 R1 c y v))
 (sb:sc G (Succ n)b)(sx:sc G n x)
 (use:forall K f,mv G K f->forall W R H,derives K (model W R (Succ W))->derives K (super W R (Succ W) H)->
 derives K (pass W H (rn f n)(rn f u)(rn f v))->derives K (rf f Z)):derives G Z.
Proof.
 destruct sb as [B [T [MB st]]],sx as [A [S [MA su]]].
 pose (xs:=[v;u;y;x;c;b;n]);pose (L:=sum xs).
 pose (aux:=[W0;W1;p 0;p 2;q 0;q 2;B;A;lim L]);pose (W:=sum aux).
 eapply (ArithmeticSuperdevelopmentComparisonTables.tables G W W);intros K f R H F m mr mh ms.
 apply (use K f m (rn f W) R H mr mh).
 assert (pay:forall t,ArithmeticFusedZeroSelection.position t aux->derives K (Le (rn f t)(rn f W))) by (intros t inside;exact (m _ (ArithmeticFusedZeroSelection.component G aux t inside))).
 assert (sl:derives K (Le (lim (rn f L)) (rn f W))) by (rewrite <-ArithmeticSuperdevelopmentSubstitutionSupply.limit_rename;apply pay;member aux).
 pose (sq:=ArithmeticSuperdevelopmentSubstitutionSupply.square K (rn f L) _ _ _ _ _ _ ms mr mh sl sl sl).
 eapply (square_at K _ _ _ _ _ (rn f n)(rn f b)(rn f c)(rn f x)(rn f y)(rn f u)(rn f v) sq).
 - intros j bound;destruct j as [|[|[|[|[|[|[|j]]]]]]]; cbn [nth] in *;try (cbn in bound;lia).
   all:match goal with |-derives _ (Le (rn ?g ?a) _)=>apply (m (Le a L));unfold L,xs;ArithmeticFusedZeroSelection.pick end.
 - pose proof (m _ st) as t;rewrite fact_rename in t;pose proof (m _ MB) as a;rewrite model_rename in a;eapply (ArithmeticModelCarrier.original_fact K (rn f B) (rn f W));[apply pay;member aux|exact a|exact ms|exact t].
 - pose proof (m _ su) as t;rewrite fact_rename in t;pose proof (m _ MA) as a;rewrite model_rename in a;eapply (ArithmeticModelCarrier.original_fact K (rn f A) (rn f W));[apply pay;member aux|exact a|exact ms|exact t].
 - pose proof (m _ mp) as a;rewrite frame_rename in a;pose proof (m _ eb) as z;rewrite optional_ren in z.
   eapply or_elim;[exact z|apply or_left,here|].
   eapply (promote_body _ (ren f p));[apply under;exact a|apply under;exact mr|apply under;exact mh| | |apply here];apply under,pay;member aux.
 - pose proof (m _ mq) as a;rewrite frame_rename in a;pose proof (m _ ex) as z;rewrite actual_rename in z.
   eapply (promote K (ren f q));[exact a|exact mr|exact mh| | |exact z];apply pay;member aux.
 - pose proof (m _ s0) as t;rewrite raw_ren in t;pose proof (m _ m0) as a;rewrite model_rename in a;eapply (ArithmeticModelCarrier.original_fact K (rn f W0) (rn f W));[apply pay;member aux|exact a|exact mr|exact t].
 - pose proof (m _ s1) as t;rewrite raw_ren in t;pose proof (m _ m1) as a;rewrite model_rename in a;eapply (ArithmeticModelCarrier.original_fact K (rn f W1) (rn f W));[apply pay;member aux|exact a|exact mr|exact t].
Defined.
Definition supply G p q W0 R0 W1 R1 n b c x y u v Z (mp:derives G (frame p))(mq:derives G (frame q))
 (m0:derives G (model W0 R0 (Succ W0)))(m1:derives G (model W1 R1 (Succ W1)))
 (eb:derives G (obs p (Succ n)b c))(ex:derives G (actual q n x y))(s0:derives G (raw W0 R0 b x u))(s1:derives G (raw W1 R1 c y v))
 (sb:sc G (Succ n)b)(sx:sc G n x)
 (use:forall K f,mv G K f->forall W R H,derives K (model W R (Succ W))->derives K (super W R (Succ W) H)->
 derives K (pass W H (rn f n)(rn f u)(rn f v))->derives K (rf f Z)):derives G Z.
Proof.
 eapply (supply_optional G p q W0 R0 W1 R1 n b c x y u v Z);[exact mp|exact mq|exact m0|exact m1|apply or_right;exact eb|exact ex|exact s0|exact s1|exact sb|exact sx|exact use].
Defined.
Theorem absorb G N p q s W0 R0 W1 R1 n b c x y u v z (mp:derives G (frame p))(mq:derives G (frame q))(ms:derives G (frame s))
 (m0:derives G (model W0 R0 (Succ W0)))(m1:derives G (model W1 R1 (Succ W1)))
 (eb:derives G (obs p (Succ n)b c))(ex:derives G (actual q n x y))(eu:derives G (obs s n u z))
 (s0:derives G (raw W0 R0 b x u))(s1:derives G (raw W1 R1 c y v))(sb:sc G (Succ n)b)(sx:sc G n x)(su:sc G n u)
 (mn:derives G (ArithmeticHereditaryNormalSetup.conditions N))(nv:derives G (ArithmeticHereditaryNormalSyntax.normal N n v)):derives G (Eq v z).
Proof.
 eapply (supply G p q W0 R0 W1 R1 n b c x y u v _ mp mq m0 m1 eb ex s0 s1 sb sx).
 intros K f move W R H mr mh step;pose proof (move _ ms) as sm;rewrite frame_rename in sm;pose proof (move _ eu) as endp;rewrite obs_rename in endp.
 pose proof (move _ mn) as nm;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in nm;pose proof (move _ nv) as nf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf.
 exact (ArithmeticGuardedSweepAbsorption.one K _ (ren f s) _ _ _ _ _ _ _ _ nm mr mh sm (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move su) step endp nf).
Qed.
End ArithmeticGuardedSubstitutionSweep.
Print Assumptions ArithmeticGuardedSubstitutionSweep.absorb.
