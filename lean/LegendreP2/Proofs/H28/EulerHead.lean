import LegendreP2.Proofs.H28.EulerPrefix
namespace LegendreP2.Proofs.H28.EulerPrefix
private def receipt : ℕ → ℕ := fun k =>
  (((#[
    0x3c5e6a213c5e6a213b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca003b9aca00, 0x3d8fb4dd3d8fb4dd3d68fc1f3d68fc1f3d68fc1f3d68fc1f3d68fc1f3d68fc1f3d2b17593d2b17593d2b17593d2b17593cd00ccb3cd00ccb3c5e6a213c5e6a21, 0x3dee23c03dee23c03dee23c03dee23c03ddc9a153ddc9a153dc94ffe3dc94ffe3dc94ffe3dc94ffe3db1992d3db1992d3db1992d3db1992d3db1992d3db1992d,
    0x3e1a492c3e1a492c3e119a5d3e119a5d3e0852593e0852593e0852593e0852593e0852593e0852593dfcce4b3dfcce4b3dfcce4b3dfcce4b3dfcce4b3dfcce4b, 0x3e2dee863e2dee863e2dee863e2dee863e2dee863e2dee863e27e0823e27e0823e2179f43e2179f43e2179f43e2179f43e1a492c3e1a492c3e1a492c3e1a492c, 0x3e3bd8403e3bd8403e3bd8403e3bd8403e3bd8403e3bd8403e37c7013e37c7013e37c7013e37c7013e37c7013e37c7013e3319253e3319253e3319253e331925,
    0x3e4af9e13e4af9e13e48446a3e48446a3e4574c93e4574c93e4574c93e4574c93e426c0a3e426c0a3e3f443b3e3f443b3e3f443b3e3f443b3e3bd8403e3bd840, 0x3e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4d7f053e4af9e13e4af9e1, 0x3e54bd2f3e54bd2f3e54bd2f3e54bd2f3e5313503e5313503e515ceb3e515ceb3e515ceb3e515ceb3e515ceb3e515ceb3e4f7d573e4f7d573e4f7d573e4f7d57,
    0x3e58e6093e58e6093e5798673e5798673e5798673e5798673e5798673e5798673e562fab3e562fab3e54bd2f3e54bd2f3e54bd2f3e54bd2f3e54bd2f3e54bd2f, 0x3e5c54ff3e5c54ff3e5b42523e5b42523e5b42523e5b42523e5b42523e5b42523e5a1b833e5a1b833e5a1b833e5a1b833e58e6093e58e6093e58e6093e58e609, 0x3e5e506f3e5e506f3e5e506f3e5e506f3e5e506f3e5e506f3e5e506f3e5e506f3e5e506f3e5e506f3e5d55893e5d55893e5c54ff3e5c54ff3e5c54ff3e5c54ff,
    0x3e61b1913e61b1913e61b1913e61b1913e61b1913e61b1913e61b1913e61b1913e60e2103e60e2103e600e523e600e523e600e523e600e523e5f31b33e5f31b3, 0x3e626a193e626a193e626a193e626a193e626a193e626a193e626a193e626a193e626a193e626a193e626a193e626a193e61b1913e61b1913e61b1913e61b191, 0x3e64e2933e64e2933e64e2933e64e2933e64e2933e64e2933e644b4a3e644b4a3e644b4a3e644b4a3e63aeaa3e63aeaa3e630f453e630f453e630f453e630f45,
    0x3e6682163e6682163e6682163e6682163e65ffbf3e65ffbf3e65ffbf3e65ffbf3e65ffbf3e65ffbf3e65ffbf3e65ffbf3e65ffbf3e65ffbf3e6572593e657259, 0x3e67e6913e67e6913e67751b3e67751b3e67751b3e67751b3e67751b3e67751b3e66fe673e66fe673e66fe673e66fe673e66fe673e66fe673e6682163e668216, 0x3e698fd43e698fd43e698fd43e698fd43e6929533e6929533e68c15b3e68c15b3e68c15b3e68c15b3e68565c3e68565c3e68565c3e68565c3e68565c3e68565c,
    0x3e69ef723e69ef723e69ef723e69ef723e69ef723e69ef723e69ef723e69ef723e69ef723e69ef723e698fd43e698fd43e698fd43e698fd43e698fd43e698fd4, 0x3e6b40d63e6b40d63e6aef2a3e6aef2a3e6aef2a3e6aef2a3e6a9b633e6a9b633e6a46883e6a46883e6a46883e6a46883e69ef723e69ef723e69ef723e69ef72, 0x3e6b8bbd3e6b8bbd3e6b8bbd3e6b8bbd3e6b40d63e6b40d63e6b40d63e6b40d63e6b40d63e6b40d63e6b40d63e6b40d63e6b40d63e6b40d63e6b40d63e6b40d6,
    0x3e6c5b833e6c5b833e6c18253e6c18253e6bd3ff3e6bd3ff3e6bd3ff3e6bd3ff3e6bd3ff3e6bd3ff3e6bd3ff3e6bd3ff3e6bd3ff3e6bd3ff3e6b8bbd3e6b8bbd, 0x3e6cdd063e6cdd063e6cdd063e6cdd063e6cdd063e6cdd063e6cdd063e6cdd063e6c9d5c3e6c9d5c3e6c9d5c3e6c9d5c3e6c9d5c3e6c9d5c3e6c5b833e6c5b83, 0x3e6d8e083e6d8e083e6d8e083e6d8e083e6d54ea3e6d54ea3e6d54ea3e6d54ea3e6d54ea3e6d54ea3e6d19f13e6d19f13e6d19f13e6d19f13e6d19f13e6d19f1,
    0x3e6e303a3e6e303a3e6dfc2d3e6dfc2d3e6dfc2d3e6dfc2d3e6dfc2d3e6dfc2d3e6dfc2d3e6dfc2d3e6dc5f63e6dc5f63e6dc5f63e6dc5f63e6dc5f63e6dc5f6, 0x3e6e94483e6e94483e6e94483e6e94483e6e94483e6e94483e6e633e3e6e633e3e6e633e3e6e633e3e6e633e3e6e633e3e6e633e3e6e633e3e6e303a3e6e303a, 0x3e6ef1493e6ef1493e6ef1493e6ef1493e6ef1493e6ef1493e6ef1493e6ef1493e6ef1493e6ef1493e6ec3013e6ec3013e6e94483e6e94483e6e94483e6e9448,
    0x3e6f9d8d3e6f9d8d3e6f9d8d3e6f9d8d3e6f73c13e6f73c13e6f73c13e6f73c13e6f49313e6f49313e6f49313e6f49313e6f49313e6f49313e6f1d713e6f1d71, 0x3e70141b3e70141b3e6fed833e6fed833e6fed833e6fed833e6fc63d3e6fc63d3e6fc63d3e6fc63d3e6fc63d3e6fc63d3e6fc63d3e6fc63d3e6f9d8d3e6f9d8d, 0x3e705ffa3e705ffa3e705ffa3e705ffa3e705ffa3e705ffa3e705ffa3e705ffa3e705ffa3e705ffa3e705ffa3e705ffa3e703a5e3e703a5e3e703a5e3e703a5e,
    0x3e70c8533e70c8533e70c8533e70c8533e70a64e3e70a64e3e70a64e3e70a64e3e7083b93e7083b93e7083b93e7083b93e7083b93e7083b93e7083b93e7083b9, 0x3e7129543e7129543e7109ad3e7109ad3e7109ad3e7109ad3e7109ad3e7109ad3e70e9433e70e9433e70e9433e70e9433e70c8533e70c8533e70c8533e70c853, 0x3e7165853e7165853e7165853e7165853e71478a3e71478a3e7129543e7129543e7129543e7129543e7129543e7129543e7129543e7129543e7129543e712954,
    0x3e71818a3e71818a3e7165853e7165853e7165853e7165853e7165853e7165853e7165853e7165853e7165853e7165853e7165853e7165853e7165853e716585, 0x3e71b7603e71b7603e719cf23e719cf23e719cf23e719cf23e719cf23e719cf23e719cf23e719cf23e719cf23e719cf23e71818a3e71818a3e71818a3e71818a, 0x3e7203b93e7203b93e7203b93e7203b93e71ea933e71ea933e71d13f3e71d13f3e71d13f3e71d13f3e71d13f3e71d13f3e71b7603e71b7603e71b7603e71b760,
    0x3e7234263e7234263e7234263e7234263e721c5a3e721c5a3e721c5a3e721c5a3e721c5a3e721c5a3e721c5a3e721c5a3e721c5a3e721c5a3e7203b93e7203b9, 0x3e7279043e7279043e7279043e7279043e7279043e7279043e7262513e7262513e724b773e724b773e724b773e724b773e724b773e724b773e7234263e723426, 0x3e72d0073e72d0073e72d0073e72d0073e72baa13e72baa13e72a5173e72a5173e72a5173e72a5173e728f453e728f453e728f453e728f453e728f453e728f45,
    0x3e72e49f3e72e49f3e72e49f3e72e49f3e72e49f3e72e49f3e72e49f3e72e49f3e72d0073e72d0073e72d0073e72d0073e72d0073e72d0073e72d0073e72d007, 0x3e7333383e7333383e731ffe3e731ffe3e731ffe3e731ffe3e731ffe3e731ffe3e730c683e730c683e730c683e730c683e72f8933e72f8933e72e49f3e72e49f, 0x3e7358dd3e7358dd3e7358dd3e7358dd3e7358dd3e7358dd3e7358dd3e7358dd3e7358dd3e7358dd3e7346193e7346193e7333383e7333383e7333383e733338,
    0x3e738e6d3e738e6d3e738e6d3e738e6d3e737cda3e737cda3e737cda3e737cda3e737cda3e737cda3e736af73e736af73e736af73e736af73e7358dd3e7358dd, 0x3e73b0483e73b0483e739f993e739f993e739f993e739f993e739f993e739f993e739f993e739f993e739f993e739f993e738e6d3e738e6d3e738e6d3e738e6d, 0x3e73c0973e73c0973e73c0973e73c0973e73c0973e73c0973e73c0973e73c0973e73c0973e73c0973e73b0483e73b0483e73b0483e73b0483e73b0483e73b048,
    0x3e73ef383e73ef383e73dff63e73dff63e73dff63e73dff63e73dff63e73dff63e73d0733e73d0733e73d0733e73d0733e73d0733e73d0733e73d0733e73d073, 0x3e740d153e740d153e740d153e740d153e740d153e740d153e740d153e740d153e73fe3b3e73fe3b3e73fe3b3e73fe3b3e73ef383e73ef383e73ef383e73ef38, 0x3e7438143e7438143e7438143e7438143e7438143e7438143e7429ec3e7429ec3e7429ec3e7429ec3e741b9e3e741b9e3e741b9e3e741b9e3e741b9e3e741b9e,
    0x3e7453a93e7453a93e7453a93e7453a93e7453a93e7453a93e7453a93e7453a93e7453a93e7453a93e7445f13e7445f13e7445f13e7445f13e7438143e743814, 0x3e746dcd3e746dcd3e7460e53e7460e53e7460e53e7460e53e7460e53e7460e53e7460e53e7460e53e7460e53e7460e53e7453a93e7453a93e7453a93e7453a9, 0x3e7486ca3e7486ca3e7486ca3e7486ca3e747a533e747a533e746dcd3e746dcd3e746dcd3e746dcd3e746dcd3e746dcd3e746dcd3e746dcd3e746dcd3e746dcd,
    0x3e74b6f73e74b6f73e74ab093e74ab093e749f0d3e749f0d3e749f0d3e749f0d3e7492f33e7492f33e7486ca3e7486ca3e7486ca3e7486ca3e7486ca3e7486ca, 0x3e74c29c3e74c29c3e74c29c3e74c29c3e74c29c3e74c29c3e74c29c3e74c29c3e74b6f73e74b6f73e74b6f73e74b6f73e74b6f73e74b6f73e74b6f73e74b6f7, 0x3e74e4253e74e4253e74e4253e74e4253e74d9093e74d9093e74cde03e74cde03e74cde03e74cde03e74c29c3e74c29c3e74c29c3e74c29c3e74c29c3e74c29c,
    0x3e74f9cf3e74f9cf3e74ef273e74ef273e74ef273e74ef273e74ef273e74ef273e74ef273e74ef273e74ef273e74ef273e74ef273e74ef273e74ef273e74ef27, 0x3e75194d3e75194d3e75194d3e75194d3e75194d3e75194d3e75194d3e75194d3e750ee23e750ee23e750ee23e750ee23e75045f3e75045f3e74f9cf3e74f9cf, 0x3e7523443e7523443e7523443e7523443e75194d3e75194d3e75194d3e75194d3e75194d3e75194d3e75194d3e75194d3e75194d3e75194d3e75194d3e75194d,
    0x3e7536d93e7536d93e7536d93e7536d93e7536d93e7536d93e7536d93e7536d93e752d243e752d243e752d243e752d243e752d243e752d243e752d243e752d24, 0x3e7552f03e7552f03e7549ae3e7549ae3e7549ae3e7549ae3e7540583e7540583e7540583e7540583e7540583e7540583e7540583e7540583e7536d93e7536d9, 0x3e75651a3e75651a3e75651a3e75651a3e75651a3e75651a3e755c143e755c143e755c143e755c143e755c143e755c143e7552f03e7552f03e7552f03e7552f0,
    0x3e7576903e7576903e7576903e7576903e756dde3e756dde3e756dde3e756dde3e75651a3e75651a3e75651a3e75651a3e75651a3e75651a3e75651a3e75651a, 0x3e7587a23e7587a23e7587a23e7587a23e7587a23e7587a23e7587a23e7587a23e757f263e757f263e757f263e757f263e757f263e757f263e7576903e757690, 0x3e75983a3e75983a3e75983a3e75983a3e75983a3e75983a3e75983a3e75983a3e75983a3e75983a3e758ffb3e758ffb3e758ffb3e758ffb3e758ffb3e758ffb,
    0x3e75b8063e75b8063e75b0293e75b0293e75a8443e75a8443e75a8443e75a8443e75a8443e75a8443e75a0473e75a0473e75a0473e75a0473e75983a3e75983a, 0x3e75c76a3e75c76a3e75c76a3e75c76a3e75c76a3e75c76a3e75bfbc3e75bfbc3e75b8063e75b8063e75b8063e75b8063e75b8063e75b8063e75b8063e75b806, 0x3e75dde13e75dde13e75dde13e75dde13e75d6753e75d6753e75cf023e75cf023e75cf023e75cf023e75cf023e75cf023e75cf023e75cf023e75cf023e75cf02,
    0x3e75f3963e75f3963e75ec6a3e75ec6a3e75ec6a3e75ec6a3e75ec6a3e75ec6a3e75e5293e75e5293e75dde13e75dde13e75dde13e75dde13e75dde13e75dde1, 0x3e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f3963e75f396, 0x3e760f153e760f153e760f153e760f153e760f153e760f153e7608453e7608453e7608453e7608453e7601693e7601693e75fa863e75fa863e75fa863e75fa86,
    0x3e76230e3e76230e3e761c7c3e761c7c3e761c7c3e761c7c3e761c7c3e761c7c3e761c7c3e761c7c3e7615d23e7615d23e7615d23e7615d23e7615d23e7615d2, 0x3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e76298e3e76298e3e76298e3e76298e3e76298e3e76298e3e76230e3e76230e3e76230e3e76230e, 0x3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc3e762ffc,
    0x3e7642653e7642653e7642653e7642653e763c563e763c563e763c563e763c563e763c563e763c563e763c563e763c563e763c563e763c563e76362c3e76362c, 0x3e764e3f3e764e3f3e76485f3e76485f3e76485f3e76485f3e76485f3e76485f3e76485f3e76485f3e76485f3e76485f3e7642653e7642653e7642653e764265, 0x3e7659d23e7659d23e7659d23e7659d23e7659d23e7659d23e7654103e7654103e7654103e7654103e7654103e7654103e764e3f3e764e3f3e764e3f3e764e3f,
    0x3e7665133e7665133e765f813e765f813e765f813e765f813e765f813e765f813e765f813e765f813e765f813e765f813e765f813e765f813e7659d23e7659d2, 0x3e7675843e7675843e7670173e7670173e7670173e7670173e7670173e7670173e766a9c3e766a9c3e766a9c3e766a9c3e766a9c3e766a9c3e7665133e766513, 0x3e7680483e7680483e7680483e7680483e7680483e7680483e7680483e7680483e7680483e7680483e767aed3e767aed3e767aed3e767aed3e767aed3e767aed,
    0x3e768ab53e768ab53e768ab53e768ab53e7685893e7685893e7685893e7685893e7685893e7685893e7685893e7685893e7685893e7685893e7680483e768048, 0x3e768fbc3e768fbc3e768ab53e768ab53e768ab53e768ab53e768ab53e768ab53e768ab53e768ab53e768ab53e768ab53e768ab53e768ab53e768ab53e768ab5, 0x3e76a3943e76a3943e76a3943e76a3943e769ea93e769ea93e7699ba3e7699ba3e7699ba3e7699ba3e7699ba3e7699ba3e7694bf3e7694bf3e7694bf3e7694bf,
    0x3e76b6eb3e76b6eb3e76b6eb3e76b6eb3e76b21f3e76b21f3e76b21f3e76b21f3e76ad4b3e76ad4b3e76a8733e76a8733e76a8733e76a8733e76a3943e76a394, 0x3e76c0533e76c0533e76c0533e76c0533e76c0533e76c0533e76bba13e76bba13e76b6eb3e76b6eb3e76b6eb3e76b6eb3e76b6eb3e76b6eb3e76b6eb3e76b6eb, 0x3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb,
    0x3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb3e76c4fb, 0x3e76d2243e76d2243e76cdcb3e76cdcb3e76cdcb3e76cdcb3e76cdcb3e76cdcb3e76c9683e76c9683e76c9683e76c9683e76c9683e76c9683e76c4fb3e76c4fb, 0x3e76d6703e76d6703e76d6703e76d6703e76d6703e76d6703e76d6703e76d6703e76d6703e76d6703e76d2243e76d2243e76d2243e76d2243e76d2243e76d224,
    0x3e76daa03e76daa03e76daa03e76daa03e76daa03e76daa03e76daa03e76daa03e76d6703e76d6703e76d6703e76d6703e76d6703e76d6703e76d6703e76d670, 0x3e76dec13e76dec13e76dec13e76dec13e76dec13e76dec13e76dec13e76dec13e76dec13e76dec13e76dec13e76dec13e76dec13e76dec13e76daa03e76daa0, 0x3e76eed63e76eed63e76eed63e76eed63e76eed63e76eed63e76ead83e76ead83e76ead83e76ead83e76e6d43e76e6d43e76e2cd3e76e2cd3e76e2cd3e76e2cd,
    0x3e76fe7c3e76fe7c3e76fa9a3e76fa9a3e76f6b53e76f6b53e76f6b53e76f6b53e76f2cb3e76f2cb3e76f2cb3e76f2cb3e76f2cb3e76f2cb3e76f2cb3e76f2cb, 0x3e7702563e7702563e7702563e7702563e7702563e7702563e7702563e7702563e7702563e7702563e7702563e7702563e76fe7c3e76fe7c3e76fe7c3e76fe7c, 0x3e770d973e770d973e770d973e770d973e7709dd3e7709dd3e7706203e7706203e7706203e7706203e7706203e7706203e7706203e7706203e7706203e770620,
    0x3e771c513e771c513e771c513e771c513e7718ab3e7718ab3e7718ab3e7718ab3e7718ab3e7718ab3e7714fe3e7714fe3e7714fe3e7714fe3e77114c3e77114c, 0x3e771fe83e771fe83e771fe83e771fe83e771fe83e771fe83e771fe83e771fe83e771c513e771c513e771c513e771c513e771c513e771c513e771c513e771c51, 0x3e7726f03e7726f03e7726f03e7726f03e7723713e7723713e7723713e7723713e7723713e7723713e7723713e7723713e771fe83e771fe83e771fe83e771fe8,
    0x3e772dcc3e772dcc3e772a613e772a613e772a613e772a613e772a613e772a613e7726f03e7726f03e7726f03e7726f03e7726f03e7726f03e7726f03e7726f0, 0x3e7734913e7734913e7734913e7734913e7734913e7734913e7734913e7734913e7731323e7731323e7731323e7731323e7731323e7731323e772dcc3e772dcc, 0x3e773e843e773e843e773e843e773e843e773b3a3e773b3a3e773b3a3e773b3a3e773b3a3e773b3a3e773b3a3e773b3a3e7737e83e7737e83e7737e83e7737e8,
    0x3e7745003e7745003e7741c93e7741c93e7741c93e7741c93e7741c93e7741c93e7741c93e7741c93e7741c93e7741c93e7741c93e7741c93e7741c93e7741c9, 0x3e7751b23e7751b23e774e8b3e774e8b3e774e8b3e774e8b3e774b603e774b603e7748333e7748333e7748333e7748333e7748333e7748333e7745003e774500, 0x3e775b0b3e775b0b3e775b0b3e775b0b3e7757f23e7757f23e7757f23e7757f23e7757f23e7757f23e7754d33e7754d33e7751b23e7751b23e7751b23e7751b2,
    0x3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775b0b3e775b0b3e775b0b3e775b0b3e775b0b3e775b0b, 0x3e7761163e7761163e7761163e7761163e7761163e7761163e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a3e775e1a, 0x3e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7767003e7767003e77640d3e77640d3e77640d3e77640d,
    0x3e776ccd3e776ccd3e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f13e7769f1, 0x3e77754c3e77754c3e77727d3e77727d3e77727d3e77727d3e77727d3e77727d3e77727d3e77727d3e77727d3e77727d3e776fa63e776fa63e776ccd3e776ccd, 0x3e777ad43e777ad43e777ad43e777ad43e7778113e7778113e77754c3e77754c3e77754c3e77754c3e77754c3e77754c3e77754c3e77754c3e77754c3e77754c,
    0x3e7780433e7780433e777d8f3e777d8f3e777d8f3e777d8f3e777d8f3e777d8f3e777d8f3e777d8f3e777ad43e777ad43e777ad43e777ad43e777ad43e777ad4, 0x3e77859e3e77859e3e77859e3e77859e3e77859e3e77859e3e7782f33e7782f33e7782f33e7782f33e7782f33e7782f33e7780433e7780433e7780433e778043, 0x3e7788443e7788443e7788443e7788443e7788443e7788443e7788443e7788443e7788443e7788443e7788443e7788443e7788443e7788443e7788443e778844,
    0x3e7792923e7792923e7790023e7790023e778d713e778d713e778d713e778d713e778add3e778add3e778add3e778add3e778add3e778add3e7788443e778844, 0x3e7795193e7795193e7795193e7795193e7795193e7795193e7792923e7792923e7792923e7792923e7792923e7792923e7792923e7792923e7792923e779292, 0x3e7797993e7797993e7797993e7797993e7797993e7797993e7797993e7797993e7797993e7797993e7797993e7797993e7795193e7795193e7795193e779519,
    0x3e779c833e779c833e779c833e779c833e779c833e779c833e779c833e779c833e779a113e779a113e779a113e779a113e779a113e779a113e779a113e779a11, 0x3e779eea3e779eea3e779eea3e779eea3e779eea3e779eea3e779eea3e779eea3e779c833e779c833e779c833e779c833e779c833e779c833e779c833e779c83, 0x3e77a3a23e77a3a23e77a3a23e77a3a23e77a1483e77a1483e77a1483e77a1483e77a1483e77a1483e779eea3e779eea3e779eea3e779eea3e779eea3e779eea,
    0x3e77acf63e77acf63e77acf63e77acf63e77acf63e77acf63e77acf63e77acf63e77aaa43e77aaa43e77a8503e77a8503e77a8503e77a8503e77a5fa3e77a5fa, 0x3e77b1873e77b1873e77af423e77af423e77af423e77af423e77af423e77af423e77af423e77af423e77af423e77af423e77af423e77af423e77acf63e77acf6, 0x3e77b6063e77b6063e77b6063e77b6063e77b6063e77b6063e77b3c83e77b3c83e77b3c83e77b3c83e77b3c83e77b3c83e77b1873e77b1873e77b1873e77b187,
    0x3e77ba6b3e77ba6b3e77b8393e77b8393e77b6063e77b6063e77b6063e77b6063e77b6063e77b6063e77b6063e77b6063e77b6063e77b6063e77b6063e77b606, 0x3e77bc943e77bc943e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b3e77ba6b, 0x3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb,
    0x3e77c2ee3e77c2ee3e77c2ee3e77c2ee3e77c0d63e77c0d63e77c0d63e77c0d63e77c0d63e77c0d63e77bebb3e77bebb3e77bebb3e77bebb3e77bebb3e77bebb, 0x3e77c9203e77c9203e77c7123e77c7123e77c7123e77c7123e77c5023e77c5023e77c5023e77c5023e77c5023e77c5023e77c2ee3e77c2ee3e77c2ee3e77c2ee, 0x3e77cb2d,
    ] : Array Nat)[k/16]?.getD 0) >>> (32*(k%16))) % 2^32
set_option maxRecDepth 5000 in
private theorem group0 : ∀ i : Fin 32, Step receipt (0+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group32 : ∀ i : Fin 32, Step receipt (32+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group64 : ∀ i : Fin 32, Step receipt (64+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group96 : ∀ i : Fin 32, Step receipt (96+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group128 : ∀ i : Fin 32, Step receipt (128+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group160 : ∀ i : Fin 32, Step receipt (160+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group192 : ∀ i : Fin 32, Step receipt (192+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group224 : ∀ i : Fin 32, Step receipt (224+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group256 : ∀ i : Fin 32, Step receipt (256+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group288 : ∀ i : Fin 32, Step receipt (288+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group320 : ∀ i : Fin 32, Step receipt (320+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group352 : ∀ i : Fin 32, Step receipt (352+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group384 : ∀ i : Fin 32, Step receipt (384+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group416 : ∀ i : Fin 32, Step receipt (416+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group448 : ∀ i : Fin 32, Step receipt (448+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group480 : ∀ i : Fin 32, Step receipt (480+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group512 : ∀ i : Fin 32, Step receipt (512+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group544 : ∀ i : Fin 32, Step receipt (544+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group576 : ∀ i : Fin 32, Step receipt (576+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group608 : ∀ i : Fin 32, Step receipt (608+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group640 : ∀ i : Fin 32, Step receipt (640+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group672 : ∀ i : Fin 32, Step receipt (672+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group704 : ∀ i : Fin 32, Step receipt (704+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group736 : ∀ i : Fin 32, Step receipt (736+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group768 : ∀ i : Fin 32, Step receipt (768+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group800 : ∀ i : Fin 32, Step receipt (800+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group832 : ∀ i : Fin 32, Step receipt (832+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group864 : ∀ i : Fin 32, Step receipt (864+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group896 : ∀ i : Fin 32, Step receipt (896+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group928 : ∀ i : Fin 32, Step receipt (928+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group960 : ∀ i : Fin 32, Step receipt (960+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group992 : ∀ i : Fin 32, Step receipt (992+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1024 : ∀ i : Fin 32, Step receipt (1024+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1056 : ∀ i : Fin 32, Step receipt (1056+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1088 : ∀ i : Fin 32, Step receipt (1088+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1120 : ∀ i : Fin 32, Step receipt (1120+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1152 : ∀ i : Fin 32, Step receipt (1152+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1184 : ∀ i : Fin 32, Step receipt (1184+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1216 : ∀ i : Fin 32, Step receipt (1216+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1248 : ∀ i : Fin 32, Step receipt (1248+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1280 : ∀ i : Fin 32, Step receipt (1280+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1312 : ∀ i : Fin 32, Step receipt (1312+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1344 : ∀ i : Fin 32, Step receipt (1344+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1376 : ∀ i : Fin 32, Step receipt (1376+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1408 : ∀ i : Fin 32, Step receipt (1408+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1440 : ∀ i : Fin 32, Step receipt (1440+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1472 : ∀ i : Fin 32, Step receipt (1472+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1504 : ∀ i : Fin 32, Step receipt (1504+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1536 : ∀ i : Fin 32, Step receipt (1536+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1568 : ∀ i : Fin 32, Step receipt (1568+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1600 : ∀ i : Fin 32, Step receipt (1600+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1632 : ∀ i : Fin 32, Step receipt (1632+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1664 : ∀ i : Fin 32, Step receipt (1664+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1696 : ∀ i : Fin 32, Step receipt (1696+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1728 : ∀ i : Fin 32, Step receipt (1728+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1760 : ∀ i : Fin 32, Step receipt (1760+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1792 : ∀ i : Fin 32, Step receipt (1792+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1824 : ∀ i : Fin 32, Step receipt (1824+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1856 : ∀ i : Fin 32, Step receipt (1856+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1888 : ∀ i : Fin 32, Step receipt (1888+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1920 : ∀ i : Fin 32, Step receipt (1920+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1952 : ∀ i : Fin 32, Step receipt (1952+i.val) := by decide +kernel
set_option maxRecDepth 5000 in
private theorem group1984 : ∀ i : Fin 16, Step receipt (1984+i.val) := by decide +kernel
private theorem valid (k : ℕ) (hk : k < 2000) : Step receipt k := by
  by_cases h1 : k < 1024
  ·
    by_cases h2 : k < 512
    ·
      by_cases h3 : k < 256
      ·
        by_cases h4 : k < 128
        ·
          by_cases h5 : k < 64
          ·
            by_cases h6 : k < 32
            ·
              have hh := group0 ⟨k-0, by omega⟩
              simpa only [show 0+(k-0) = k by omega] using hh
            ·
              have hh := group32 ⟨k-32, by omega⟩
              simpa only [show 32+(k-32) = k by omega] using hh
          ·
            by_cases h6 : k < 96
            ·
              have hh := group64 ⟨k-64, by omega⟩
              simpa only [show 64+(k-64) = k by omega] using hh
            ·
              have hh := group96 ⟨k-96, by omega⟩
              simpa only [show 96+(k-96) = k by omega] using hh
        ·
          by_cases h5 : k < 192
          ·
            by_cases h6 : k < 160
            ·
              have hh := group128 ⟨k-128, by omega⟩
              simpa only [show 128+(k-128) = k by omega] using hh
            ·
              have hh := group160 ⟨k-160, by omega⟩
              simpa only [show 160+(k-160) = k by omega] using hh
          ·
            by_cases h6 : k < 224
            ·
              have hh := group192 ⟨k-192, by omega⟩
              simpa only [show 192+(k-192) = k by omega] using hh
            ·
              have hh := group224 ⟨k-224, by omega⟩
              simpa only [show 224+(k-224) = k by omega] using hh
      ·
        by_cases h4 : k < 384
        ·
          by_cases h5 : k < 320
          ·
            by_cases h6 : k < 288
            ·
              have hh := group256 ⟨k-256, by omega⟩
              simpa only [show 256+(k-256) = k by omega] using hh
            ·
              have hh := group288 ⟨k-288, by omega⟩
              simpa only [show 288+(k-288) = k by omega] using hh
          ·
            by_cases h6 : k < 352
            ·
              have hh := group320 ⟨k-320, by omega⟩
              simpa only [show 320+(k-320) = k by omega] using hh
            ·
              have hh := group352 ⟨k-352, by omega⟩
              simpa only [show 352+(k-352) = k by omega] using hh
        ·
          by_cases h5 : k < 448
          ·
            by_cases h6 : k < 416
            ·
              have hh := group384 ⟨k-384, by omega⟩
              simpa only [show 384+(k-384) = k by omega] using hh
            ·
              have hh := group416 ⟨k-416, by omega⟩
              simpa only [show 416+(k-416) = k by omega] using hh
          ·
            by_cases h6 : k < 480
            ·
              have hh := group448 ⟨k-448, by omega⟩
              simpa only [show 448+(k-448) = k by omega] using hh
            ·
              have hh := group480 ⟨k-480, by omega⟩
              simpa only [show 480+(k-480) = k by omega] using hh
    ·
      by_cases h3 : k < 768
      ·
        by_cases h4 : k < 640
        ·
          by_cases h5 : k < 576
          ·
            by_cases h6 : k < 544
            ·
              have hh := group512 ⟨k-512, by omega⟩
              simpa only [show 512+(k-512) = k by omega] using hh
            ·
              have hh := group544 ⟨k-544, by omega⟩
              simpa only [show 544+(k-544) = k by omega] using hh
          ·
            by_cases h6 : k < 608
            ·
              have hh := group576 ⟨k-576, by omega⟩
              simpa only [show 576+(k-576) = k by omega] using hh
            ·
              have hh := group608 ⟨k-608, by omega⟩
              simpa only [show 608+(k-608) = k by omega] using hh
        ·
          by_cases h5 : k < 704
          ·
            by_cases h6 : k < 672
            ·
              have hh := group640 ⟨k-640, by omega⟩
              simpa only [show 640+(k-640) = k by omega] using hh
            ·
              have hh := group672 ⟨k-672, by omega⟩
              simpa only [show 672+(k-672) = k by omega] using hh
          ·
            by_cases h6 : k < 736
            ·
              have hh := group704 ⟨k-704, by omega⟩
              simpa only [show 704+(k-704) = k by omega] using hh
            ·
              have hh := group736 ⟨k-736, by omega⟩
              simpa only [show 736+(k-736) = k by omega] using hh
      ·
        by_cases h4 : k < 896
        ·
          by_cases h5 : k < 832
          ·
            by_cases h6 : k < 800
            ·
              have hh := group768 ⟨k-768, by omega⟩
              simpa only [show 768+(k-768) = k by omega] using hh
            ·
              have hh := group800 ⟨k-800, by omega⟩
              simpa only [show 800+(k-800) = k by omega] using hh
          ·
            by_cases h6 : k < 864
            ·
              have hh := group832 ⟨k-832, by omega⟩
              simpa only [show 832+(k-832) = k by omega] using hh
            ·
              have hh := group864 ⟨k-864, by omega⟩
              simpa only [show 864+(k-864) = k by omega] using hh
        ·
          by_cases h5 : k < 960
          ·
            by_cases h6 : k < 928
            ·
              have hh := group896 ⟨k-896, by omega⟩
              simpa only [show 896+(k-896) = k by omega] using hh
            ·
              have hh := group928 ⟨k-928, by omega⟩
              simpa only [show 928+(k-928) = k by omega] using hh
          ·
            by_cases h6 : k < 992
            ·
              have hh := group960 ⟨k-960, by omega⟩
              simpa only [show 960+(k-960) = k by omega] using hh
            ·
              have hh := group992 ⟨k-992, by omega⟩
              simpa only [show 992+(k-992) = k by omega] using hh
  ·
    by_cases h2 : k < 1536
    ·
      by_cases h3 : k < 1280
      ·
        by_cases h4 : k < 1152
        ·
          by_cases h5 : k < 1088
          ·
            by_cases h6 : k < 1056
            ·
              have hh := group1024 ⟨k-1024, by omega⟩
              simpa only [show 1024+(k-1024) = k by omega] using hh
            ·
              have hh := group1056 ⟨k-1056, by omega⟩
              simpa only [show 1056+(k-1056) = k by omega] using hh
          ·
            by_cases h6 : k < 1120
            ·
              have hh := group1088 ⟨k-1088, by omega⟩
              simpa only [show 1088+(k-1088) = k by omega] using hh
            ·
              have hh := group1120 ⟨k-1120, by omega⟩
              simpa only [show 1120+(k-1120) = k by omega] using hh
        ·
          by_cases h5 : k < 1216
          ·
            by_cases h6 : k < 1184
            ·
              have hh := group1152 ⟨k-1152, by omega⟩
              simpa only [show 1152+(k-1152) = k by omega] using hh
            ·
              have hh := group1184 ⟨k-1184, by omega⟩
              simpa only [show 1184+(k-1184) = k by omega] using hh
          ·
            by_cases h6 : k < 1248
            ·
              have hh := group1216 ⟨k-1216, by omega⟩
              simpa only [show 1216+(k-1216) = k by omega] using hh
            ·
              have hh := group1248 ⟨k-1248, by omega⟩
              simpa only [show 1248+(k-1248) = k by omega] using hh
      ·
        by_cases h4 : k < 1408
        ·
          by_cases h5 : k < 1344
          ·
            by_cases h6 : k < 1312
            ·
              have hh := group1280 ⟨k-1280, by omega⟩
              simpa only [show 1280+(k-1280) = k by omega] using hh
            ·
              have hh := group1312 ⟨k-1312, by omega⟩
              simpa only [show 1312+(k-1312) = k by omega] using hh
          ·
            by_cases h6 : k < 1376
            ·
              have hh := group1344 ⟨k-1344, by omega⟩
              simpa only [show 1344+(k-1344) = k by omega] using hh
            ·
              have hh := group1376 ⟨k-1376, by omega⟩
              simpa only [show 1376+(k-1376) = k by omega] using hh
        ·
          by_cases h5 : k < 1472
          ·
            by_cases h6 : k < 1440
            ·
              have hh := group1408 ⟨k-1408, by omega⟩
              simpa only [show 1408+(k-1408) = k by omega] using hh
            ·
              have hh := group1440 ⟨k-1440, by omega⟩
              simpa only [show 1440+(k-1440) = k by omega] using hh
          ·
            by_cases h6 : k < 1504
            ·
              have hh := group1472 ⟨k-1472, by omega⟩
              simpa only [show 1472+(k-1472) = k by omega] using hh
            ·
              have hh := group1504 ⟨k-1504, by omega⟩
              simpa only [show 1504+(k-1504) = k by omega] using hh
    ·
      by_cases h3 : k < 1792
      ·
        by_cases h4 : k < 1664
        ·
          by_cases h5 : k < 1600
          ·
            by_cases h6 : k < 1568
            ·
              have hh := group1536 ⟨k-1536, by omega⟩
              simpa only [show 1536+(k-1536) = k by omega] using hh
            ·
              have hh := group1568 ⟨k-1568, by omega⟩
              simpa only [show 1568+(k-1568) = k by omega] using hh
          ·
            by_cases h6 : k < 1632
            ·
              have hh := group1600 ⟨k-1600, by omega⟩
              simpa only [show 1600+(k-1600) = k by omega] using hh
            ·
              have hh := group1632 ⟨k-1632, by omega⟩
              simpa only [show 1632+(k-1632) = k by omega] using hh
        ·
          by_cases h5 : k < 1728
          ·
            by_cases h6 : k < 1696
            ·
              have hh := group1664 ⟨k-1664, by omega⟩
              simpa only [show 1664+(k-1664) = k by omega] using hh
            ·
              have hh := group1696 ⟨k-1696, by omega⟩
              simpa only [show 1696+(k-1696) = k by omega] using hh
          ·
            by_cases h6 : k < 1760
            ·
              have hh := group1728 ⟨k-1728, by omega⟩
              simpa only [show 1728+(k-1728) = k by omega] using hh
            ·
              have hh := group1760 ⟨k-1760, by omega⟩
              simpa only [show 1760+(k-1760) = k by omega] using hh
      ·
        by_cases h4 : k < 1920
        ·
          by_cases h5 : k < 1856
          ·
            by_cases h6 : k < 1824
            ·
              have hh := group1792 ⟨k-1792, by omega⟩
              simpa only [show 1792+(k-1792) = k by omega] using hh
            ·
              have hh := group1824 ⟨k-1824, by omega⟩
              simpa only [show 1824+(k-1824) = k by omega] using hh
          ·
            by_cases h6 : k < 1888
            ·
              have hh := group1856 ⟨k-1856, by omega⟩
              simpa only [show 1856+(k-1856) = k by omega] using hh
            ·
              have hh := group1888 ⟨k-1888, by omega⟩
              simpa only [show 1888+(k-1888) = k by omega] using hh
        ·
          by_cases h5 : k < 1984
          ·
            by_cases h6 : k < 1952
            ·
              have hh := group1920 ⟨k-1920, by omega⟩
              simpa only [show 1920+(k-1920) = k by omega] using hh
            ·
              have hh := group1952 ⟨k-1952, by omega⟩
              simpa only [show 1952+(k-1952) = k by omega] using hh
          ·
            have hh := group1984 ⟨k-1984, by omega⟩
            simpa only [show 1984+(k-1984) = k by omega] using hh
theorem headBound (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 11 < p) :
    (∏ p ∈ T.filter (· < 2000), (1+2/((p:ℝ)*(p-1)))) ≤ 104804/100000 := by
  apply (prefixBound T pr receipt 2000 (by decide +kernel) valid).trans
  have h : receipt 2000 ≤ 1048040000 := by decide +kernel
  apply (div_le_iff₀ (by norm_num)).mpr
  calc (receipt 2000:ℝ) ≤ (1048040000:ℝ) := by exact_mod_cast h
       _ = _ := by norm_num
#print axioms headBound
end LegendreP2.Proofs.H28.EulerPrefix
