(** One original-rule reserve contains a typed checker large enough for both
    returning readback squares. Its four tables and its individual witnesses
    also fit in the original destination, without iterating another sweep. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedModelSyntax
 ArithmeticTypedSourceTransfer ArithmeticProjectedSourceReserve ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice ArithmeticFusedZeroBinderPrice
 ArithmeticCapturedSquarePrice ArithmeticNeutralClassifierReadback ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram.
Module ArithmeticCapturedIntermediate.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation it:=iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ins:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation pay:=ArithmeticSourceModelWitnesses.limit.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation seed0:=ArithmeticGreedyBoundedEndpoint.seed.
Local Opaque iterate.
Record room G P I Q v:=Room {
 model:derives G (conditions I);
 from_children:derives G (inc P I);
 to_original:derives G (inc I Q);
 syntax_paid:derives G (Le (it 3413 v)(syntax_bound I));
 normal_paid:derives G (Le (it 3413 v)(normal_bound I));
 syntax_bound_paid:derives G (Le (syntax_bound I)(it 3669 v));
 normal_bound_paid:derives G (Le (normal_bound I)(it 3669 v));
 witness_room:derives G (Le (Add (syntax_bound I)(normal_bound I))(it 3671 v));
 storage_room:forall i,derives G (Le (nth i [syntax_table I;normal_table I;worker_table I;entry_table I] Zero)(it 3669 v))}.
Definition raise_room G P I Q v J g (m:ext G J g)(R:room G P I Q v):room J (rename_parameters g P)(rename_parameters g I)(rename_parameters g Q)(rn g v).
Proof.
 destruct R as [M P0 Q0 S N SB NB W St];constructor.
 - pose proof (m _ M) as c;rewrite conditions_rename in c;exact c.
 - pose proof (m _ P0) as c;rewrite ArithmeticTypedSourceTransfer.includes_rename in c;exact c.
 - pose proof (m _ Q0) as c;rewrite ArithmeticTypedSourceTransfer.includes_rename in c;exact c.
 - pose proof (m _ S) as c;cbn [rename_formula] in c;rewrite iterate_rename in c;exact c.
 - pose proof (m _ N) as c;cbn [rename_formula] in c;rewrite iterate_rename in c;exact c.
 - pose proof (m _ SB) as c;cbn [rename_formula] in c;rewrite iterate_rename in c;exact c.
 - pose proof (m _ NB) as c;cbn [rename_formula] in c;rewrite iterate_rename in c;exact c.
 - pose proof (m _ W) as c;cbn [rename_formula rename_term] in c;rewrite iterate_rename in c;exact c.
 - intro i;pose proof (m _ (St i)) as c;cbn [rename_formula] in c;rewrite iterate_rename in c;destruct i as [|[|[|[|i]]]];cbn [nth] in c|-*;try exact c;destruct i;exact c.
Qed.
Local Ltac lower B:=eapply transitive;[exact B|apply increasing].
Theorem open G P Q v X (MP:derives G (conditions P))(MQ:derives G (conditions Q))(SP:derives G (Le (syntax_bound P)(it 3413 v)))(NP:derives G (Le (normal_bound P)(it 3413 v)))
 (S:derives G (Le (it 3669 v)(syntax_bound Q)))(N:derives G (Le (it 3669 v)(normal_bound Q)))
 (go:forall J f I,ext G J f->room J (rename_parameters f P) I (rename_parameters f Q)(rn f v)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (it 3413 v));intros J f R U T A m s0 s1 s2 s3 mi.
 assert (same:rn f (it 3413 v)=it 3413 (rn f v)) by apply iterate_rename.
 rewrite same in mi,s0,s1,s2,s3;pose (K:=it 3413 (rn f v));pose (I:=ins K R U T A).
 pose proof (ArithmeticSourceModelWitnesses.carriers J K K (reflexive _ _)) as cc;change (derives J (And (Le (syntax_bound I)(it 256 K))(Le (normal_bound I)(it 256 K)))) in cc;unfold K in cc;rewrite <-iterate_add in cc.
 pose proof (and_left _ _ _ cc) as cs;pose proof (and_right _ _ _ cc) as cn.
 pose proof (m _ MP) as mp;rewrite conditions_rename in mp;pose proof (m _ MQ) as mq;rewrite conditions_rename in mq.
 assert (s:derives J (Le K (syntax_bound I))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert (n:derives J (Le K (normal_bound I))) by apply ArithmeticTypedModelSyntax.normal_cover.
 eapply (go J f I m);constructor;[exact mi| | |exact s|exact n|exact cs|exact cn| |].
 - apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mi|apply and_intro;[eapply transitive;[|exact s];pose proof (m _ SP) as z;cbn [rename_formula] in z;rewrite same in z;exact z|eapply transitive;[|exact n];pose proof (m _ NP) as z;cbn [rename_formula] in z;rewrite same in z;exact z]]].
 - apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mi|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mq|apply and_intro;[eapply transitive;[exact cs|pose proof (m _ S) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z]|eapply transitive;[exact cn|pose proof (m _ N) as z;cbn [rename_formula] in z;rewrite iterate_rename in z;exact z]]]].
 - rewrite (iterate_add 2 3669);apply sum_bound;assumption.
 - pose proof (ArithmeticSourceModelWitnesses.storage J K K (reflexive _ _)) as cap;unfold pay,K in cap;rewrite <-iterate_add in cap.
   intros [|[|[|[|i]]]];cbn [nth];first [eapply transitive;[first [exact s0|exact s1|exact s2|exact s3]|exact cap]|destruct i;apply zero].
Qed.
Definition literal G e a b c r d i k w p wa wc wt wx v q j h u z X (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (go:forall J f I,ext G J f->room J (rename_parameters f (at_model w)) I (rename_parameters f (at_model b))(rn f v)->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as C;destruct C as [M N L ps pn bs bn nn dd].
 pose proof (ArithmeticProjectedSourceReserve.beta 3669 ltac:(lia) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as reserve.
 eapply open;[exact M|exact N|lower ps|lower pn|eapply and_left;exact reserve|eapply and_right;exact reserve|exact go].
Qed.
Theorem normal G O I v n t (M:derives G (conditions O))(J:derives G (conditions I))(S:derives G (Le (it 3413 v)(syntax_bound I)))(N:derives G (Le (it 3413 v)(normal_bound I)))
 (D:derives G (Le n (it 301 v)))(T:derives G (Le t (it 301 v)))(F:derives G (nf O n t)):derives G (nf I n t).
Proof.
 assert (b:derives G (Le (seed0 n t)(it 386 v))) by (rewrite (iterate_add 85 301);apply (ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticGreedyLocalPrice.seed_sub ArithmeticGreedyLocalPrice.seed_height);assumption).
 eapply (ArithmeticSourceModelWitnesses.with_model G (seed0 n t));intros K f R U T0 A mv _ _ _ _ ss;rewrite ArithmeticHereditaryNormalSyntax.normal_rename;rewrite ArithmeticGreedyBoundedEndpoint.seed_ren in ss.
 pose (small:=ins (seed0 (rn f n)(rn f t)) R U T0 A).
 pose proof (mv _ M) as mo;rewrite conditions_rename in mo;pose proof (mv _ J) as mj;rewrite conditions_rename in mj;pose proof (mv _ F) as ff;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in ff.
 pose proof (ArithmeticGreedyBoundedEndpoint.recover K (rename_parameters f O)(rn f n)(rn f t) R U T0 A mo ff ss) as fn.
 pose proof (mv _ b) as bb;cbn [rename_formula] in bb;rewrite ArithmeticGreedyBoundedEndpoint.seed_ren,iterate_rename in bb;pose proof (ArithmeticSourceModelWitnesses.carriers _ _ _ bb) as cc;rewrite <-iterate_add in cc.
 pose proof (mv _ S) as sx;cbn [rename_formula] in sx;rewrite iterate_rename in sx;pose proof (mv _ N) as nx;cbn [rename_formula] in nx;rewrite iterate_rename in nx.
 eapply (ArithmeticTypedSourceTransfer.auxiliary K small (rename_parameters f I) ArithmeticNormalizedProgram.Normal [rn f n;rn f t]);[|exact fn].
 apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact ss|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mj|apply and_intro;[eapply transitive;[eapply and_left;exact cc|eapply transitive;[apply (height_monotone (256+386) 3413);lia|exact sx]]|eapply transitive;[eapply and_right;exact cc|eapply transitive;[apply (height_monotone (256+386) 3413);lia|exact nx]]]]].
Qed.
End ArithmeticCapturedIntermediate.
Print Assumptions ArithmeticCapturedIntermediate.literal.
Print Assumptions ArithmeticCapturedIntermediate.normal.
