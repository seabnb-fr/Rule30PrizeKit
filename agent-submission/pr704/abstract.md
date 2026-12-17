For every append chain $(n, y, z)$ of Trevor Cappallo's right-edge construction, every age $t$ and every width $w$, the matched enlarged interior prefix of the black-pair field of the appended seed has exactly the black-pair count of the original (`Rule30Submission.append_chain_count`): $\mathrm{inner}(z,t,w+n)=\mathrm{inner}(y,t,w)$. The inserted strip carries no black pair at any age (`appended_strip_blank`), and including the edge pair changes the count only by the parity of $n$ (`append_chain_total`).

What is new: the kit's `Rule30LiftedSaturation` builds the append chains and their bits; kit pull request #704 adds these exact all-age pair counts, the extension the maintainers asked for when they declined a pair-transport version.

Method: the append lemmas of `Rule30LiftedSaturation` transport bits along the chain; summing the adjacent-pair indicator over the matched prefix, the inserted strip contributes zero and the edge term is fixed by the parity of the number of appends.

Not claimed: anything about the singleton orbit's center column or Problem 1 itself.
